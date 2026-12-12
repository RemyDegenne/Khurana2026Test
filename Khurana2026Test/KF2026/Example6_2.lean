/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Khurana2026Test.KF2026.Defs

/-!
# Example 6.2: conditional first-order stochastic dominance

The observations are pairs `(x, z) ∈ [0, 1]²`, and the local set holds the laws whose first
marginal dominates the second in the first order: `P(x ≤ c) ≤ P(z ≤ c)` for every `c`
[KF26, Example 6.2]. The set is nonempty and compact, the graph of the constant correspondence is
Borel, and the set is neither locally dominated nor a finite-feature null [KF26, Appendix E.2.1].
The paper also notes that the set is convex.

## References

* [KF26] D. Khurana and R. Frongillo, *Test supermartingales are complete for locally defined
  sequential hypotheses*, version of August 30, 2026.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Khurana2026Test

/-- The laws on `[0, 1]²` whose first marginal dominates the second in the first order
[KF26, Example 6.2]. -/
def fosdLaws : Set (ProbabilityMeasure (unitInterval × unitInterval)) :=
  {Q | ∀ c : unitInterval, Q.toMeasure {p | p.1 ≤ c} ≤ Q.toMeasure {p | p.2 ≤ c}}

/-- **Conditional first-order stochastic dominance** [KF26, Example 6.2]. -/
theorem example_6_2 :
    fosdLaws.Nonempty ∧ IsCompact fosdLaws ∧
      (∀ t, MeasurableSet (localGraph (fun _ _ ↦ fosdLaws) t)) ∧
      ¬ IsLocallyDominated fosdLaws ∧ ¬ IsFiniteFeatureNull fosdLaws := by
  sorry

end Khurana2026Test
