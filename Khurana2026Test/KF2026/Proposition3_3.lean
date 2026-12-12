/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Khurana2026Test.KF2026.Defs
public import Khurana2026Test.ForLMLExplore.MeasureTheory.Constructions.Polish.SemiAnalytic

/-!
# Proposition 3.3: the finite-horizon initial-value bound

If an upper semianalytic process `E` has robust stopped value at most `c` at the bounded universally
measurable stopping times, then its finite-horizon robust Snell envelopes have time-zero value at
most `c` [KF26, Proposition 3.3]. The paper states it first for `c = 1`.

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

/-- **The finite-horizon initial-value bound** [KF26, Proposition 3.3]. -/
theorem proposition_3_3 (hK : IsAnalyticLocalModel K) {E : (t : ℕ) → (Fin t → Y) → ℝ≥0∞}
    (hE : ∀ t, UpperSemiAnalytic (E t)) {c : ℝ≥0∞} (hc : robustStoppedValue K E ≤ c) (N : ℕ) :
    finiteSnell K E N 0 ![] ≤ c := by
  sorry

end Khurana2026Test
