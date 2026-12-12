/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Khurana2026Test.KF2026.Defs

/-!
# Example 6.1: bounded conditional means

The bounded conditional mean model on `[0, 1]` with mean `m ∈ (0, 1)` [KF26, Example 6.1]: its local
set is nonempty and compact, the graph of the constant correspondence is Borel, the set is not
locally dominated, it is the finite-feature null of `Φ(y) = y` and `S = {m}`, and for
`λ ∈ [-1 / (1 - m), 1 / m]` the betting factor `1 + λ (y - m)` is nonnegative with mean `1` under
every law of the set. The paper also notes that the set is convex.

## References

* [KF26] D. Khurana and R. Frongillo, *Test supermartingales are complete for locally defined
  sequential hypotheses*, version of August 30, 2026.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Khurana2026Test

/-- **Bounded conditional means** [KF26, Example 6.1]. -/
theorem example_6_1 {m : ℝ} (hm : m ∈ Ioo 0 1) :
    (boundedMeanLaws m).Nonempty ∧ IsCompact (boundedMeanLaws m) ∧
      (∀ t, MeasurableSet (localGraph (fun _ _ ↦ boundedMeanLaws m) t)) ∧
      ¬ IsLocallyDominated (boundedMeanLaws m) ∧ IsFiniteFeatureNull (boundedMeanLaws m) ∧
      ∀ l ∈ Icc (-(1 - m)⁻¹) m⁻¹, (∀ y : unitInterval, 0 ≤ 1 + l * ((y : ℝ) - m)) ∧
        ∀ Q ∈ boundedMeanLaws m, ∫ y, (1 + l * ((y : ℝ) - m)) ∂Q.toMeasure = 1 := by
  sorry

end Khurana2026Test
