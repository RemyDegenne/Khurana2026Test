/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Khurana2026Test.KF2026.ParameterizedSnell
import Khurana2026Test.ForLMLExplore.MeasureTheory.Constructions.Polish.Reflection

/-!
# Proposition 4.1: a Borel hull with the same stopped-value cost

An analytic family of sets `D t` of pairs of a history and a real is contained in a Borel family
`B t` with the same robust stopped-value cost `C(B) = C(D)`, the robust stopped value of the section
lengths [KF26, Proposition 4.1]. The paper takes `D ⊆ H × [0, ∞)` and assumes `C(D) < ∞`; the
statement takes the sections in `ℝ`, and `C(D) = ∞` is allowed.

The bound `C(S) ≤ C(D)` is a `Π¹₁` on `Σ¹₁` property of `S` by Lemma D.3 of [KF26], and the first
reflection theorem gives a Borel superset of `D` with this property.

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

/-- The robust stopped-value cost is monotone under inclusion [KF26, §4.1]. -/
lemma robustStoppedValue_sectionLength_mono {Y : Type*} [MeasurableSpace Y]
    {K : (t : ℕ) → (Fin t → Y) → Set (ProbabilityMeasure Y)} {D B : (t : ℕ) → Set ((Fin t → Y) × ℝ)}
    (hDB : ∀ t, D t ⊆ B t) :
    robustStoppedValue K (sectionLength D) ≤ robustStoppedValue K (sectionLength B) :=
  robustStoppedValue_mono fun t _ ↦ measure_mono fun _ hu ↦ hDB t hu

/-- **A Borel hull preserving the stopped-value cost** [KF26, Proposition 4.1]. -/
theorem proposition_4_1 (hK : IsAnalyticLocalModel K) {D : (t : ℕ) → Set ((Fin t → Y) × ℝ)}
    (hD : ∀ t, AnalyticSet (D t)) :
    ∃ B : (t : ℕ) → Set ((Fin t → Y) × ℝ), (∀ t, MeasurableSet (B t)) ∧ (∀ t, D t ⊆ B t) ∧
      robustStoppedValue K (sectionLength B) = robustStoppedValue K (sectionLength D) := by
  -- the pairs of a history, of any length, and of a real form a Polish space `X`
  let X : Type _ := Σ t : ℕ, (Fin t → Y) × ℝ
  have : PolishSpace X := { }
  let _ : MeasurableSpace X := borel X
  have : BorelSpace X := ⟨rfl⟩
  let ι : (t : ℕ) → (Fin t → Y) × ℝ → X := fun t p ↦ ⟨t, p⟩
  have hι (t : ℕ) : Continuous (ι t) :=
    continuous_sigmaMk (σ := fun t : ℕ ↦ (Fin t → Y) × ℝ) (i := t)
  -- the property `C(S) ≤ C(D)` of a subset `S` of `X`
  let Φ : Set X → Prop := fun S ↦
    robustStoppedValue K (sectionLength fun t ↦ ι t ⁻¹' S) ≤
      robustStoppedValue K (sectionLength D)
  have hΦ : CoanalyticOnAnalytic Φ := by
    refine coanalyticOnAnalytic_def.2 fun A hA ↦ ?_
    simp only [Φ, not_le]
    exact upperSemiAnalytic_robustStoppedValue_sectionLength hK
      (D := fun t ↦ {q | (q.1, ι t q.2) ∈ A})
      (fun t ↦ hA.preimage (continuous_fst.prodMk ((hι t).comp continuous_snd))) _
  have hD' : AnalyticSet (⋃ t, ι t '' D t) :=
    .iUnion fun t ↦ (hD t).image_of_continuous (hι t)
  have hD_pre (t : ℕ) : ι t ⁻¹' (⋃ t, ι t '' D t) = D t := by
    ext p
    simp only [mem_preimage, mem_iUnion, mem_image]
    refine ⟨?_, fun hp ↦ ⟨t, p, hp, rfl⟩⟩
    rintro ⟨t', p', hp', h⟩
    cases h
    exact hp'
  obtain ⟨B, hB, hDB, hΦB⟩ := exists_measurableSet_superset_of_coanalyticOnAnalytic hΦ hD'
    (by simp only [Φ, hD_pre, le_refl])
  have hDB' (t : ℕ) : D t ⊆ ι t ⁻¹' B := by
    rw [← hD_pre t]
    exact preimage_mono hDB
  exact ⟨fun t ↦ ι t ⁻¹' B, fun t ↦ (hι t).measurable hB, hDB',
    le_antisymm hΦB (robustStoppedValue_sectionLength_mono hDB')⟩

end Khurana2026Test
