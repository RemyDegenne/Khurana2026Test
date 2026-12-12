/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Khurana2026Test.KF2026.Defs
import Khurana2026Test.KF2026.BoundedMean
import LMLExplore.MeasureTheory.Measure.ProbabilityMeasure.Separable
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel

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

/-- The laws on `[0, 1]` with mean `m` are the finite-feature null of `Φ(y) = y` and `S = {m}`
[KF26, Example 6.1]. -/
lemma isFiniteFeatureNull_boundedMeanLaws (m : ℝ) : IsFiniteFeatureNull (boundedMeanLaws m) := by
  refine ⟨1, fun y _ ↦ (y : ℝ), {fun _ ↦ m}, by fun_prop, singleton_nonempty _,
    convex_singleton _, fun Q ↦ ?_⟩
  have hi : ∀ i : Fin 1, Integrable (fun y : unitInterval ↦ (fun _ : Fin 1 ↦ (y : ℝ)) i)
    Q.toMeasure := fun _ ↦ integrable_coe_unitInterval Q
  have heq (i : Fin 1) : (∫ y : unitInterval, (fun _ : Fin 1 ↦ (y : ℝ)) ∂Q.toMeasure) i =
      ∫ y, (y : ℝ) ∂Q.toMeasure := eval_integral hi i
  refine ⟨fun hQ ↦ ⟨integrable_pi_iff.2 hi, ?_⟩, fun hQ ↦ ?_⟩
  · exact funext fun i ↦ (heq i).trans hQ
  · exact (heq 0).symm.trans (congrFun hQ.2 0)

/-- **Bounded conditional means** [KF26, Example 6.1]. -/
theorem example_6_1 {m : ℝ} (hm : m ∈ Ioo 0 1) :
    (boundedMeanLaws m).Nonempty ∧ IsCompact (boundedMeanLaws m) ∧
      (∀ t, MeasurableSet (localGraph (fun _ _ ↦ boundedMeanLaws m) t)) ∧
      ¬ IsLocallyDominated (boundedMeanLaws m) ∧ IsFiniteFeatureNull (boundedMeanLaws m) ∧
      ∀ l ∈ Icc (-(1 - m)⁻¹) m⁻¹, (∀ y : unitInterval, 0 ≤ 1 + l * ((y : ℝ) - m)) ∧
        ∀ Q ∈ boundedMeanLaws m, ∫ y, (1 + l * ((y : ℝ) - m)) ∂Q.toMeasure = 1 := by
  have h1 : 0 < 1 - m := by linarith [hm.2]
  refine ⟨boundedMeanLaws_nonempty (Ioo_subset_Icc_self hm), isCompact_boundedMeanLaws m,
    fun t ↦ ?_, not_isLocallyDominated_boundedMeanLaws hm, isFiniteFeatureNull_boundedMeanLaws m,
    fun l hl ↦ ⟨fun y ↦ ?_, fun Q hQ ↦ integral_add_mul_sub hQ 1 l⟩⟩
  · exact measurable_snd (isCompact_boundedMeanLaws m).isClosed.measurableSet
  · -- the betting factor is affine in `y`, and nonnegative at `0` and `1`
    have h2 : 0 ≤ 1 - l * m := by
      have := mul_le_mul_of_nonneg_right hl.2 hm.1.le
      rw [inv_mul_cancel₀ hm.1.ne'] at this
      linarith
    have h3 : 0 ≤ 1 + l * (1 - m) := by
      have := mul_le_mul_of_nonneg_right hl.1 h1.le
      rw [neg_mul, inv_mul_cancel₀ h1.ne'] at this
      linarith
    have h4 := mul_nonneg (unitInterval.one_sub_nonneg y) h2
    have h5 := mul_nonneg (unitInterval.nonneg y) h3
    linarith

end Khurana2026Test
