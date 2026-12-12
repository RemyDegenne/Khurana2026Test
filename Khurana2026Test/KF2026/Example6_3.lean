/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Khurana2026Test.KF2026.Defs
public import LMLExplore.EValues.SubGaussian.Null

/-!
# Example 6.3: conditional sub-Gaussianity

The local set of the conditional sub-Gaussian model holds the laws `Q` on `ℝ` with
`E_Q[e^{λY}] ≤ e^{λ² / 2}` for every real `λ`, LMLExplore's `subgaussianNull 1`
[KF26, Example 6.3]. The set is nonempty and compact, the graph of the constant correspondence is
Borel, and the set is neither locally dominated nor a finite-feature null [KF26, Appendix E.2.2].
The paper also notes that the set is convex.

## References

* [KF26] D. Khurana and R. Frongillo, *Test supermartingales are complete for locally defined
  sequential hypotheses*, version of August 30, 2026.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Khurana2026Test

/-- The `1`-sub-Gaussian laws on `ℝ` [KF26, Example 6.3]. -/
def subGaussianLaws : Set (ProbabilityMeasure ℝ) :=
  {Q | Q.toMeasure ∈ subgaussianNull 1}

/-- **Conditional sub-Gaussianity** [KF26, Example 6.3]. -/
theorem example_6_3 :
    subGaussianLaws.Nonempty ∧ IsCompact subGaussianLaws ∧
      (∀ t, MeasurableSet (localGraph (fun _ _ ↦ subGaussianLaws) t)) ∧
      ¬ IsLocallyDominated subGaussianLaws ∧ ¬ IsFiniteFeatureNull subGaussianLaws := by
  sorry

end Khurana2026Test
