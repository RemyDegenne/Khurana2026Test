/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Khurana2026Test.KF2026.Defs
public import Mathlib.Analysis.Convex.Function
import Khurana2026Test.KF2026.BoundedMean
import LMLExplore.Analysis.Convex.Subgradient

/-!
# The running example: the upper expectation is a concavification

For the bounded conditional mean model on `[0, 1]` with mean `m ∈ (0, 1)`, the largest mean of a
continuous function `f` under a law with mean `m` is the value at `m` of the least concave majorant
of `f` on `[0, 1]`, the infimum of `g m` over the concave functions `g ≥ f` on `[0, 1]`
[KF26, §3.1, running example (continued)], proved in [KF26, Appendix E.2].

The upper bound is Jensen's inequality, by a supporting line of `g` at the interior point `m`. For
the lower bound the paper uses two-point laws; here the largest mean of `f` under a law with mean
`x` is itself a concave majorant of `f`, as a function of `x`, since the laws with mean `x` and the
laws with mean `y` have convex combinations.

## References

* [KF26] D. Khurana and R. Frongillo, *Test supermartingales are complete for locally defined
  sequential hypotheses*, version of August 30, 2026.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Khurana2026Test

/-- For `x ∈ [0, 1]`, the largest mean of a continuous function under a law on `[0, 1]` with mean
`x` is attained. -/
lemma exists_isMaxOn_boundedMeanLaws {f : unitInterval → ℝ} (hf : Continuous f) {x : ℝ}
    (hx : x ∈ Icc 0 1) :
    ∃ Q ∈ boundedMeanLaws x, (∀ Q' ∈ boundedMeanLaws x,
        ∫ y, f y ∂Q'.toMeasure ≤ ∫ y, f y ∂Q.toMeasure) ∧
      ⨆ Q' : boundedMeanLaws x, ∫ y, f y ∂(Q' : ProbabilityMeasure unitInterval).toMeasure =
        ∫ y, f y ∂Q.toMeasure := by
  obtain ⟨Q, hQ, hmax⟩ := (isCompact_boundedMeanLaws x).exists_isMaxOn (boundedMeanLaws_nonempty hx)
    (ProbabilityMeasure.continuous_integral_continuousMap
      (⟨f, hf⟩ : C(unitInterval, ℝ))).continuousOn
  have hmax' : ∀ Q' ∈ boundedMeanLaws x, ∫ y, f y ∂Q'.toMeasure ≤ ∫ y, f y ∂Q.toMeasure :=
    fun Q' hQ' ↦ hmax hQ'
  have : Nonempty (boundedMeanLaws x) := ⟨⟨Q, hQ⟩⟩
  refine ⟨Q, hQ, hmax', le_antisymm (ciSup_le fun Q' ↦ hmax' Q' Q'.prop) ?_⟩
  exact le_ciSup (f := fun Q' : boundedMeanLaws x ↦
    ∫ y, f y ∂(Q' : ProbabilityMeasure unitInterval).toMeasure)
    ⟨_, forall_mem_range.2 fun Q' ↦ hmax' Q' Q'.prop⟩ ⟨Q, hQ⟩

/-- **The one-step upper expectation of the bounded mean model is a concavification**
[KF26, §3.1, running example]. -/
theorem running_example_concavification {m : ℝ} (hm : m ∈ Ioo 0 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) :
    ⨆ Q : boundedMeanLaws m, ∫ y, f y ∂(Q : ProbabilityMeasure unitInterval).toMeasure =
      ⨅ g : {g : ℝ → ℝ // ConcaveOn ℝ (Icc 0 1) g ∧ ∀ y ∈ Icc (0 : ℝ) 1, f y ≤ g y}, g.val m := by
  have hF : Continuous fun y : unitInterval ↦ f y := hf.domRestrict
  have hFi (Q : ProbabilityMeasure unitInterval) :
      Integrable (fun y : unitInterval ↦ f y) Q.toMeasure :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  -- the largest mean of `f` under a law with mean `x` is a concave majorant of `f`
  let h : ℝ → ℝ := fun x ↦
    ⨆ Q : boundedMeanLaws x, ∫ y, f y ∂(Q : ProbabilityMeasure unitInterval).toMeasure
  have hh : ConcaveOn ℝ (Icc 0 1) h := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
    obtain ⟨P, hP, -, hPx⟩ := exists_isMaxOn_boundedMeanLaws hF hx
    obtain ⟨Q, hQ, -, hQy⟩ := exists_isMaxOn_boundedMeanLaws hF hy
    obtain ⟨R, -, hR, hRz⟩ := exists_isMaxOn_boundedMeanLaws hF
      (convex_Icc (0 : ℝ) 1 hx hy ha hb hab)
    have hle := hR _ (convexComb_mem_boundedMeanLaws ha hb hab hP hQ)
    rw [integral_convexComb ha hb hab (hFi P) (hFi Q)] at hle
    simp only [h, hPx, hQy, smul_eq_mul]
    exact hle.trans_eq hRz.symm
  have hfh : ∀ y ∈ Icc (0 : ℝ) 1, f y ≤ h y := by
    intro y hy
    obtain ⟨Q, -, hmax, hQ⟩ := exists_isMaxOn_boundedMeanLaws hF hy
    have hle := hmax _ (diracProba_mem_boundedMeanLaws ⟨y, hy⟩)
    rw [toMeasure_diracProba, integral_dirac] at hle
    exact hle.trans_eq hQ.symm
  have hmI : m ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hm
  have : Nonempty {g : ℝ → ℝ // ConcaveOn ℝ (Icc 0 1) g ∧ ∀ y ∈ Icc (0 : ℝ) 1, f y ≤ g y} :=
    ⟨⟨h, hh, hfh⟩⟩
  refine le_antisymm (le_ciInf fun ⟨g, hg, hfg⟩ ↦ ?_)
    (ciInf_le (f := fun g : {g : ℝ → ℝ // ConcaveOn ℝ (Icc 0 1) g ∧
      ∀ y ∈ Icc (0 : ℝ) 1, f y ≤ g y} ↦ g.val m)
      ⟨f m, forall_mem_range.2 fun g ↦ g.prop.2 m hmI⟩ ⟨h, hh, hfh⟩)
  -- Jensen's inequality, with a supporting line of `g` at `m`
  obtain ⟨Q, hQ, -, hQm⟩ := exists_isMaxOn_boundedMeanLaws hF hmI
  rw [hQm]
  obtain ⟨l, hl⟩ := hg.neg.exists_hasSubgradientWithinAt_of_mem_interior
    (x := m) (by rwa [interior_Icc])
  have hline (y : unitInterval) : f y ≤ g m + -l 1 * (y - m) := by
    have h1 := hasSubgradientWithinAt_iff_le.1 hl y y.prop
    have h2 : l ((y : ℝ) - m) = l 1 * (y - m) := by
      rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    simp only [Pi.neg_apply, h2] at h1
    linarith [hfg y y.prop]
  have hi : Integrable (fun y : unitInterval ↦ (y : ℝ) - m) Q.toMeasure :=
    (integrable_coe_unitInterval Q).sub (integrable_const _)
  exact (integral_mono (hFi Q) ((integrable_const _).add (hi.const_mul _)) hline).trans_eq
    (integral_add_mul_sub hQ _ _)

end Khurana2026Test
