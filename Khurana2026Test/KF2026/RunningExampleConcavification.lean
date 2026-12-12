/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Khurana2026Test.KF2026.Defs
public import Mathlib.Analysis.Convex.Function

/-!
# The running example: the upper expectation is a concavification

For the bounded conditional mean model on `[0, 1]` with mean `m ∈ (0, 1)`, the largest mean of a
continuous function `f` under a law with mean `m` is the value at `m` of the least concave majorant
of `f` on `[0, 1]`, the infimum of `g m` over the concave functions `g ≥ f` on `[0, 1]`
[KF26, §3.1, running example (continued)], proved in [KF26, Appendix E.2].

## References

* [KF26] D. Khurana and R. Frongillo, *Test supermartingales are complete for locally defined
  sequential hypotheses*, version of August 30, 2026.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Khurana2026Test

/-- **The one-step upper expectation of the bounded mean model is a concavification**
[KF26, §3.1, running example]. -/
theorem running_example_concavification {m : ℝ} (hm : m ∈ Ioo 0 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) :
    ⨆ Q : boundedMeanLaws m, ∫ y, f y ∂(Q : ProbabilityMeasure unitInterval).toMeasure =
      ⨅ g : {g : ℝ → ℝ // ConcaveOn ℝ (Icc 0 1) g ∧ ∀ y ∈ Icc (0 : ℝ) 1, f y ≤ g y}, g.val m := by
  sorry

end Khurana2026Test
