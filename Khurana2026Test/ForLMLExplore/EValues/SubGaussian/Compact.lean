/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.SubGaussian.Null
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.TightNormed
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral

/-!
# The sub-Gaussian null is weakly compact

The probability measures `Q` on the line with `∫ exp (l x - σ2 l ^ 2 / 2) ∂Q ≤ 1` for every real `l`
form a compact set for the topology of weak convergence. Each of these bounds is a closed condition,
by lower semicontinuity of the integral of a nonnegative continuous function, and the bounds for
`l = 1` and `l = -1` control the tails uniformly, so that Prokhorov's theorem applies.

## Main statements

* `ProbabilityTheory.isClosed_setOf_mem_subgaussianNull`: the null is weakly closed.
* `ProbabilityTheory.isTightMeasureSet_subgaussianNull`: the null is tight.
* `ProbabilityTheory.isCompact_setOf_mem_subgaussianNull`: the null is weakly compact
  [KF26, Appendix E.2.2].

## References

* [KF26] D. Khurana and R. Frongillo, *Test supermartingales are complete for locally defined
  sequential hypotheses*, version of August 30, 2026.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-- The `σ2`-sub-Gaussian null is closed for the topology of weak convergence. -/
lemma isClosed_setOf_mem_subgaussianNull (σ2 : ℝ≥0) :
    IsClosed {Q : ProbabilityMeasure ℝ | Q.toMeasure ∈ subgaussianNull σ2} := by
  have h : {Q : ProbabilityMeasure ℝ | Q.toMeasure ∈ subgaussianNull σ2} = ⋂ l : ℝ,
      {Q | ∫⁻ x, ENNReal.ofReal (Real.exp (l * x - σ2 * l ^ 2 / 2)) ∂Q.toMeasure ≤ 1} := by
    ext Q
    simpa [mem_subgaussianNull_iff] using fun _ ↦ Q.prop
  rw [h]
  refine isClosed_iInter fun l ↦ TauCeti.isClosed_setOfPred_lintegral_le_probabilityMeasure ?_ 1
  exact (ENNReal.continuous_ofReal.comp (by fun_prop)).lowerSemicontinuous

/-- A uniform bound on the tails of the members of the `σ2`-sub-Gaussian null. -/
lemma measure_lt_norm_le_of_mem_subgaussianNull {σ2 : ℝ≥0} {μ : Measure ℝ}
    (hμ : μ ∈ subgaussianNull σ2) (r : ℝ) :
    μ {x | r < ‖x‖} ≤ 2 * ENNReal.ofReal (Real.exp (σ2 / 2 - r)) := by
  -- Markov's inequality for `exp (l x - σ2 / 2)`, with `l = 1` and `l = -1`
  have key (l : ℝ) (hl : l ^ 2 = 1) :
      μ {x | r < l * x} ≤ ENNReal.ofReal (Real.exp (σ2 / 2 - r)) := by
    have h1 := (mem_subgaussianNull_iff.1 hμ).2 l
    have h2 := mul_meas_ge_le_lintegral (μ := μ)
      (f := fun x ↦ ENNReal.ofReal (Real.exp (l * x - σ2 * l ^ 2 / 2))) (by fun_prop)
      (ENNReal.ofReal (Real.exp (r - σ2 / 2)))
    calc μ {x | r < l * x}
        ≤ μ {x | ENNReal.ofReal (Real.exp (r - σ2 / 2)) ≤
            ENNReal.ofReal (Real.exp (l * x - σ2 * l ^ 2 / 2))} := by
          refine measure_mono fun x hx ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
          rw [hl, mul_one]
          exact sub_le_sub_right (le_of_lt hx) _
      _ ≤ 1 / ENNReal.ofReal (Real.exp (r - σ2 / 2)) := by
          rw [ENNReal.le_div_iff_mul_le (.inl (by simp [Real.exp_pos]))
            (.inl ENNReal.ofReal_ne_top), mul_comm]
          exact h2.trans h1
      _ = ENNReal.ofReal (Real.exp (σ2 / 2 - r)) := by
          rw [one_div, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_sub]
  calc μ {x | r < ‖x‖} ≤ μ ({x | r < 1 * x} ∪ {x | r < -1 * x}) := by
        refine measure_mono fun x hx ↦ ?_
        simpa [Real.norm_eq_abs, lt_abs] using hx
    _ ≤ _ := (measure_union_le _ _).trans ?_
  rw [two_mul]
  exact add_le_add (key 1 (by norm_num)) (key (-1) (by norm_num))

/-- The `σ2`-sub-Gaussian null is tight. -/
lemma isTightMeasureSet_subgaussianNull (σ2 : ℝ≥0) :
    IsTightMeasureSet (subgaussianNull σ2) := by
  refine isTightMeasureSet_of_tendsto_measure_norm_gt ?_
  have hlim : Tendsto (fun r : ℝ ↦ 2 * ENNReal.ofReal (Real.exp (σ2 / 2 - r))) atTop (𝓝 0) := by
    have h : Tendsto (fun r : ℝ ↦ Real.exp (σ2 / 2 - r)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left _ _ tendsto_neg_atTop_atBot)
    simpa using ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h) (.inr ENNReal.ofNat_ne_top)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun r ↦ iSup₂_le fun _ hμ ↦ measure_lt_norm_le_of_mem_subgaussianNull hμ r

/-- **The `σ2`-sub-Gaussian null is compact** for the topology of weak convergence. -/
lemma isCompact_setOf_mem_subgaussianNull (σ2 : ℝ≥0) :
    IsCompact {Q : ProbabilityMeasure ℝ | Q.toMeasure ∈ subgaussianNull σ2} := by
  rw [← (isClosed_setOf_mem_subgaussianNull σ2).closure_eq]
  refine isCompact_closure_of_isTightMeasureSet ((isTightMeasureSet_subgaussianNull σ2).subset ?_)
  rintro _ ⟨Q, hQ, rfl⟩
  exact hQ

end ProbabilityTheory
