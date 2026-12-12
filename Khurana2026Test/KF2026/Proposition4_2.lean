/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Khurana2026Test.KF2026.Defs
public import Khurana2026Test.ForLMLExplore.MeasureTheory.Constructions.Polish.SemiAnalytic

/-!
# Proposition 4.2: process reflection

An upper semianalytic process `X` whose robust stopped value is at most its time-zero value `X_0`
is dominated, at every history, by a Borel process `R` with the same time-zero value whose robust
stopped value is at most `R_0` [KF26, Proposition 4.2]. The paper assumes `X_0 < ∞`; for
`X_0 = ∞` the constant process `∞` is such an `R`.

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

/-- **Process reflection** [KF26, Proposition 4.2]. -/
theorem proposition_4_2 (hK : IsAnalyticLocalModel K) {X : (t : ℕ) → (Fin t → Y) → ℝ≥0∞}
    (hX : ∀ t, UpperSemiAnalytic (X t)) (hXv : robustStoppedValue K X ≤ X 0 ![]) :
    ∃ R : (t : ℕ) → (Fin t → Y) → ℝ≥0∞, (∀ t, Measurable (R t)) ∧ (∀ t s, X t s ≤ R t s) ∧
      R 0 ![] = X 0 ![] ∧ robustStoppedValue K R ≤ R 0 ![] := by
  sorry

end Khurana2026Test
