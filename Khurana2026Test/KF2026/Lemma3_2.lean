/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Khurana2026Test.KF2026.Defs
public import Khurana2026Test.ForLMLExplore.MeasureTheory.Constructions.Polish.SemianalyticIntegral
public import Khurana2026Test.ForLMLExplore.MeasureTheory.Constructions.Polish.SemianalyticSelection

/-!
# Lemma 3.2: analytic dynamic-programming facts

For an analytic local model `K` and an upper semianalytic `f`, the one-step upper expectation
`T_t f` is upper semianalytic, `T_t` is monotone and continuous along increasing sequences of upper
semianalytic functions, and, when `f` is bounded, for every `δ > 0` a universally measurable
selection of `K` comes within `δ` of `T_t f` at every history [KF26, Lemma 3.2].

## References

* [KF26] D. Khurana and R. Frongillo, *Test supermartingales are complete for locally defined
  sequential hypotheses*, version of August 30, 2026.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Khurana2026Test

variable {Y : Type*} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {K : (t : ℕ) → (Fin t → Y) → Set (ProbabilityMeasure Y)}

omit [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y] in
/-- The one-step upper expectation is monotone [KF26, Lemma 3.2]. -/
lemma upperExp_mono {t : ℕ} {f g : (Fin (t + 1) → Y) → ℝ≥0∞} (hfg : f ≤ g) :
    upperExp K t f ≤ upperExp K t g :=
  fun _ ↦ iSup₂_mono fun _ _ ↦ lintegral_mono fun _ ↦ hfg _

/-- The mean of `y ↦ f (s ⊕ y)` is upper semianalytic, jointly in the history `s` and the law of
`y`, for an upper semianalytic `f`. -/
lemma upperSemiAnalytic_lintegral_snoc {t : ℕ} {f : (Fin (t + 1) → Y) → ℝ≥0∞}
    (hf : UpperSemiAnalytic f) :
    UpperSemiAnalytic fun p : (Fin t → Y) × ProbabilityMeasure Y ↦
      ∫⁻ y, f (Fin.snoc (α := fun _ ↦ Y) p.1 y) ∂p.2.toMeasure :=
  have h : Continuous fun p : (Fin t → Y) × Y ↦ Fin.snoc (α := fun _ ↦ Y) p.1 p.2 :=
    Continuous.finSnoc (A := fun _ ↦ Y) continuous_fst continuous_snd
  (hf.comp_continuous h).lintegral_probabilityMeasure

/-- For an upper semianalytic `f`, the function `y ↦ f (s ⊕ y)` is almost everywhere measurable
for every law. -/
lemma aemeasurable_snoc {t : ℕ} {f : (Fin (t + 1) → Y) → ℝ≥0∞} (hf : UpperSemiAnalytic f)
    (s : Fin t → Y) (Q : ProbabilityMeasure Y) :
    AEMeasurable (fun y ↦ f (Fin.snoc (α := fun _ ↦ Y) s y)) Q.toMeasure :=
  have h : Continuous fun y : Y ↦ Fin.snoc (α := fun _ ↦ Y) s y :=
    Continuous.finSnoc (A := fun _ ↦ Y) continuous_const continuous_id
  ((hf.comp_continuous h).nullMeasurable _).aemeasurable

/-- The one-step upper expectation of an upper semianalytic function is upper semianalytic, for an
analytic local model [KF26, Lemma 3.2]. -/
lemma upperSemiAnalytic_upperExp (hK : IsAnalyticLocalModel K) {t : ℕ}
    {f : (Fin (t + 1) → Y) → ℝ≥0∞} (hf : UpperSemiAnalytic f) :
    UpperSemiAnalytic (upperExp K t f) :=
  (upperSemiAnalytic_lintegral_snoc hf).iSup_prodMk_mem (hK t).2

/-- The one-step upper expectation is continuous along the increasing sequences of upper
semianalytic functions [KF26, Lemma 3.2]. -/
lemma iSup_upperExp {t : ℕ} {f : ℕ → (Fin (t + 1) → Y) → ℝ≥0∞}
    (hf : ∀ n, UpperSemiAnalytic (f n)) (hmono : Monotone f) (s : Fin t → Y) :
    ⨆ n, upperExp K t (f n) s = upperExp K t (fun x ↦ ⨆ n, f n x) s := by
  simp_rw [upperExp]
  rw [iSup_comm]
  refine iSup_congr fun Q ↦ ?_
  rw [iSup_comm]
  refine iSup_congr fun _ ↦ ?_
  rw [lintegral_iSup' (fun n ↦ aemeasurable_snoc (hf n) s Q)
    (ae_of_all _ fun y _ _ hmn ↦ hmono hmn _)]

/-- For every `δ > 0`, some universally measurable selection of an analytic local model comes
within `δ` of the one-step upper expectation at the histories where it is finite
[KF26, Lemma 3.2]. -/
lemma exists_universallyMeasurable_upperExp_sub_le (hK : IsAnalyticLocalModel K) {t : ℕ}
    {f : (Fin (t + 1) → Y) → ℝ≥0∞} (hf : UpperSemiAnalytic f) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ κ : (Fin t → Y) → ProbabilityMeasure Y, UniversallyMeasurable κ ∧ (∀ s, κ s ∈ K t s) ∧
      ∀ s, upperExp K t f s ≠ ∞ → upperExp K t f s - δ ≤
        ∫⁻ y, f (Fin.snoc (α := fun _ ↦ Y) s y) ∂(κ s).toMeasure := by
  rcases isEmpty_or_nonempty (Fin t → Y) with h | ⟨⟨s₀⟩⟩
  · exact ⟨isEmptyElim, (measurable_of_empty _).universallyMeasurable, isEmptyElim, isEmptyElim⟩
  have : Nonempty (ProbabilityMeasure Y) := ⟨((hK t).1 s₀).some⟩
  obtain ⟨κ, hκ, hκK, h, -⟩ :=
    (upperSemiAnalytic_lintegral_snoc hf).exists_measurable_nearMaximizer_ennreal (hK t).2 hδ
  exact ⟨κ, universallyMeasurable_of_measurable_generateFrom_analyticSet hκ,
    fun s ↦ hκK s ⟨(s, ((hK t).1 s).some), ((hK t).1 s).some_mem, rfl⟩, h⟩

/-- **Analytic dynamic-programming facts** [KF26, Lemma 3.2]. -/
theorem lemma_3_2 (hK : IsAnalyticLocalModel K) {t : ℕ} {f : (Fin (t + 1) → Y) → ℝ≥0∞}
    (hf : UpperSemiAnalytic f) :
    UpperSemiAnalytic (upperExp K t f) ∧
      (∀ g : (Fin (t + 1) → Y) → ℝ≥0∞, f ≤ g → upperExp K t f ≤ upperExp K t g) ∧
      (∀ fn : ℕ → (Fin (t + 1) → Y) → ℝ≥0∞, (∀ n, UpperSemiAnalytic (fn n)) → Monotone fn →
        (∀ x, ⨆ n, fn n x = f x) → ∀ s, ⨆ n, upperExp K t (fn n) s = upperExp K t f s) ∧
      ((∃ L, L ≠ ⊤ ∧ ∀ x, f x ≤ L) → ∀ δ : ℝ≥0∞, 0 < δ →
        ∃ κ : (Fin t → Y) → ProbabilityMeasure Y, UniversallyMeasurable κ ∧
          (∀ s, κ s ∈ K t s) ∧
          ∀ s, upperExp K t f s - δ ≤
            ∫⁻ y, f (Fin.snoc (α := fun _ ↦ Y) s y) ∂(κ s).toMeasure) := by
  refine ⟨upperSemiAnalytic_upperExp hK hf, fun g hfg ↦ upperExp_mono hfg,
    fun fn hfn hmono hsup s ↦ ?_, fun ⟨L, hL, hfL⟩ δ hδ ↦ ?_⟩
  · rw [iSup_upperExp hfn hmono, funext hsup]
  · obtain ⟨κ, hκ, hκK, h⟩ := exists_universallyMeasurable_upperExp_sub_le hK hf hδ.ne'
    refine ⟨κ, hκ, hκK, fun s ↦ h s (ne_top_of_le_ne_top hL (iSup₂_le fun Q _ ↦ ?_))⟩
    exact (lintegral_mono fun y ↦ hfL _).trans (by simp)

end Khurana2026Test
