/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Khurana2026Test.KF2026.Proposition4_1

/-!
# Proposition 4.2: process reflection

An upper semianalytic process `X` whose robust stopped value is at most its time-zero value `X_0`
is dominated, at every history, by a Borel process `R` with the same time-zero value whose robust
stopped value is at most `R_0` [KF26, Proposition 4.2]. The paper assumes `X_0 < ∞`, which the proof
does not need.

The process `X` is the section length of its strict subgraph `{(s, u) | 0 ≤ u < X s}`, an analytic
set, and `R` is the section length of a Borel hull of it with the same cost (Proposition 4.1 of
[KF26]).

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

/-- The set of the `u ≥ 0` with `u < a` has Lebesgue measure `a`, for `a` in `[0, ∞]`. -/
lemma volume_setOf_nonneg_and_ofReal_lt (a : ℝ≥0∞) :
    volume {u : ℝ | 0 ≤ u ∧ ENNReal.ofReal u < a} = a := by
  rcases eq_or_ne a ∞ with rfl | ha
  · have h : {u : ℝ | 0 ≤ u ∧ ENNReal.ofReal u < ∞} = Ici 0 := by
      ext u
      simp
    rw [h, Real.volume_Ici]
  · have h : {u : ℝ | 0 ≤ u ∧ ENNReal.ofReal u < a} = Ico 0 a.toReal := by
      ext u
      exact and_congr_right fun hu ↦ ENNReal.ofReal_lt_iff_lt_toReal hu ha
    rw [h, Real.volume_Ico, sub_zero, ENNReal.ofReal_toReal ha]

/-- **Process reflection** [KF26, Proposition 4.2]. -/
theorem proposition_4_2 (hK : IsAnalyticLocalModel K) {X : (t : ℕ) → (Fin t → Y) → ℝ≥0∞}
    (hX : ∀ t, UpperSemiAnalytic (X t)) (hXv : robustStoppedValue K X ≤ X 0 ![]) :
    ∃ R : (t : ℕ) → (Fin t → Y) → ℝ≥0∞, (∀ t, Measurable (R t)) ∧ (∀ t s, X t s ≤ R t s) ∧
      R 0 ![] = X 0 ![] ∧ robustStoppedValue K R ≤ R 0 ![] := by
  -- the strict subgraph `D` of `X`, whose section lengths are `X`
  let D : (t : ℕ) → Set ((Fin t → Y) × ℝ) := fun t ↦ {p | 0 ≤ p.2 ∧ ENNReal.ofReal p.2 < X t p.1}
  have hD (t : ℕ) : AnalyticSet (D t) :=
    (isClosed_le continuous_const continuous_snd).analyticSet.inter
      (((hX t).comp_continuous continuous_fst).analyticSet_lt (by fun_prop))
  have hDX : sectionLength D = X := by
    ext t s
    exact volume_setOf_nonneg_and_ofReal_lt (X t s)
  obtain ⟨B, hB, hDB, hBD⟩ := proposition_4_1 hK hD
  have hXB (t : ℕ) (s : Fin t → Y) : X t s ≤ sectionLength B t s := by
    rw [← hDX]
    exact measure_mono fun u hu ↦ hDB t hu
  rw [hDX] at hBD
  have h0 : sectionLength B 0 ![] = X 0 ![] :=
    le_antisymm (((apply_zero_le_robustStoppedValue hK _).trans hBD.le).trans hXv) (hXB 0 _)
  exact ⟨sectionLength B, fun t ↦ measurable_measure_prodMk_left (hB t), hXB, h0,
    (hBD.le.trans hXv).trans h0.ge⟩

end Khurana2026Test
