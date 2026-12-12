/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Khurana2026Test.KF2026.Defs

/-!
# The running example: a Borel payoff with a non-Borel Snell step

For the bounded conditional mean model with mean `m ∈ (0, 1)` and a set `B ⊆ [0, 1]²`, the payoff
`X(y₁, y₂) = 1{(y₁, h_m(y₂)) ∈ B}`, with `h_m(y) = (m - y) / m` for `y ≤ m` and
`(y - m) / (1 - m)` for `y ≥ m`, has one-step upper expectation the indicator of the projection of
`B` [KF26, §3.1, running example (continued)]: for a Borel `B` with analytic non-Borel projection,
a Borel payoff has a non-Borel one-step upper expectation. The paper takes `B` Borel; the identity
holds for every `B ⊆ [0, 1]²`.

## References

* [KF26] D. Khurana and R. Frongillo, *Test supermartingales are complete for locally defined
  sequential hypotheses*, version of August 30, 2026.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Khurana2026Test

/-- The map `h_m` of [KF26, §3.1]: `(m - y) / m` for `y ≤ m` and `(y - m) / (1 - m)` for `y ≥ m`,
the larger of the two affine maps. -/
noncomputable def hingeMap (m y : ℝ) : ℝ :=
  max ((m - y) / m) ((y - m) / (1 - m))

/-- **A Borel payoff with a non-Borel Snell step** [KF26, §3.1, running example]: the one-step upper
expectation of `1{(y₁, h_m(y₂)) ∈ B}` is the indicator of the projection of `B`. -/
theorem running_example_non_borel {m : ℝ} (hm : m ∈ Ioo 0 1) {B : Set (ℝ × ℝ)}
    (hB : B ⊆ Icc 0 1 ×ˢ Icc 0 1) :
    upperExp (fun _ _ ↦ boundedMeanLaws m) 1
        (fun x ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((x 0 : ℝ), hingeMap m (x 1))) =
      fun s ↦ (Prod.fst '' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) (s 0 : ℝ) := by
  sorry

end Khurana2026Test
