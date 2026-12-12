/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Khurana2026Test.KF2026.BoundedMean
public import Khurana2026Test.KF2026.Defs
public import LMLExplore.EValues.SubGaussian.Null
import Khurana2026Test.ForLMLExplore.EValues.SubGaussian.Compact
import Khurana2026Test.KF2026.PropositionE_1
import Khurana2026Test.KF2026.PropositionE_2
import LMLExplore.MeasureTheory.Measure.ProbabilityMeasure.Separable
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel

/-!
# Example 6.3: conditional sub-Gaussianity

The local set of the conditional sub-Gaussian model holds the laws `Q` on `ℝ` with
`E_Q[e^{λY}] ≤ e^{λ² / 2}` for every real `λ`, LMLExplore's `subgaussianNull 1`
[KF26, Example 6.3]. The set is nonempty and compact, the graph of the constant correspondence is
Borel, and the set is neither locally dominated nor a finite-feature null [KF26, Appendix E.2.2].
The paper also notes that the set is convex.

The linear independence of the exponentials is here that of the characters of a group, instead of a
Vandermonde determinant.

## Main statements

* `not_isLocallyDominated_subGaussianLaws`: the symmetric two-point laws rule out domination.
* `not_isFiniteFeatureNull_subGaussianLaws`: the exponential e-variables `expEVar l` are tight under
  the standard Gaussian law and linearly independent, so that the local set is not a finite-feature
  null.
* `example_6_3`: the claims of [KF26, Example 6.3].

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

/-- The **exponential e-variable** `exp (l y - l² / 2)` of [KF26, Example 6.3]. -/
noncomputable def expEVar (l y : ℝ) : ℝ :=
  Real.exp (l * y - l ^ 2 / 2)

/-- The local set is defined by the exponential e-variables [KF26, Example 6.3]. -/
lemma mem_subGaussianLaws_iff {Q : ProbabilityMeasure ℝ} :
    Q ∈ subGaussianLaws ↔ ∀ l, ∫⁻ y, ENNReal.ofReal (expEVar l y) ∂Q.toMeasure ≤ 1 := by
  have h : Q ∈ subGaussianLaws ↔ _ := mem_subgaussianNull_iff (σ2 := 1) (μ := Q.toMeasure)
  simp only [NNReal.coe_one, one_mul] at h
  exact h.trans (and_iff_right Q.prop)

/-- The symmetric two-point law on `{-x, x}`, for `x ∈ [-1, 1]`, is `1`-sub-Gaussian
[KF26, Appendix E.2.2]. -/
lemma twoPointLaw_mem_subGaussianLaws {x : ℝ} (hx : x ^ 2 ≤ 1) :
    twoPointLaw ⟨1 / 2, by norm_num, by norm_num⟩ (-x) x ∈ subGaussianLaws := by
  refine mem_subGaussianLaws_iff.2 fun l ↦ ?_
  have h0 (y : ℝ) : 0 ≤ expEVar l y := (Real.exp_pos _).le
  have hhalf : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [lintegral_twoPointLaw]
  simp only [hhalf]
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (h0 _)) (mul_nonneg (by norm_num) (h0 _)),
    ENNReal.ofReal_le_one]
  calc 1 / 2 * expEVar l (-x) + 1 / 2 * expEVar l x
      = Real.cosh (l * x) * Real.exp (-(l ^ 2 / 2)) := by
        rw [Real.cosh_eq, expEVar, expEVar, sub_eq_add_neg, sub_eq_add_neg, Real.exp_add,
          Real.exp_add, mul_neg]
        ring
    _ ≤ Real.exp ((l * x) ^ 2 / 2) * Real.exp (-(l ^ 2 / 2)) := by
        gcongr
        exact Real.cosh_le_exp_half_sq _
    _ ≤ 1 := by
        rw [← Real.exp_add, Real.exp_le_one_iff]
        have := mul_le_mul_of_nonneg_left hx (sq_nonneg l)
        linarith [mul_pow l x 2]

/-- The sub-Gaussian laws are not dominated by one σ-finite measure [KF26, Appendix E.2.2]. -/
lemma not_isLocallyDominated_subGaussianLaws : ¬ IsLocallyDominated subGaussianLaws := by
  have : Uncountable (Ioo (0 : ℝ) 1) := by
    rw [← not_countable_iff, countable_coe_iff]
    exact fun h ↦ (Cardinal.mk_Ioo_real zero_lt_one ▸ Cardinal.aleph0_lt_continuum).not_ge
      (Cardinal.le_aleph0_iff_set_countable.2 h)
  refine not_isLocallyDominated_of_uncountable
    (Q := fun x : Ioo (0 : ℝ) 1 ↦ twoPointLaw ⟨1 / 2, by norm_num, by norm_num⟩ (-x) x)
    (B := fun x ↦ {(x : ℝ)})
    (fun x ↦ twoPointLaw_mem_subGaussianLaws (pow_le_one₀ x.prop.1.le x.prop.2.le))
    (fun x ↦ measurableSet_singleton _) (fun x y hxy ↦ ?_) fun x ↦ ?_
  · simpa [Function.onFun, Subtype.ext_iff] using hxy
  · rw [← lintegral_indicator_one (measurableSet_singleton _), lintegral_twoPointLaw]
    norm_num

/-- The **standard Gaussian law**. -/
noncomputable def stdGaussianLaw : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 1, inferInstance⟩

/-- The exponential e-variables have mean `1` under the standard Gaussian law
[KF26, Appendix E.2.2]. -/
lemma lintegral_expEVar_stdGaussianLaw (l : ℝ) :
    ∫⁻ y, ENNReal.ofReal (expEVar l y) ∂stdGaussianLaw.toMeasure = 1 := by
  change ∫⁻ y, ENNReal.ofReal (expEVar l y) ∂gaussianReal 0 1 = 1
  have hexp (y : ℝ) : expEVar l y = Real.exp (l * y) * Real.exp (-(l ^ 2 / 2)) := by
    rw [expEVar, sub_eq_add_neg, Real.exp_add]
  have hint : Integrable (fun y ↦ expEVar l y) (gaussianReal 0 1) := by
    simp_rw [hexp]
    exact (integrable_exp_mul_gaussianReal l).mul_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun y ↦ (Real.exp_pos _).le)]
  have hmgf : ∫ y, Real.exp (l * y) ∂gaussianReal 0 1 = Real.exp (l ^ 2 / 2) := by
    simpa [mgf] using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) l
  simp_rw [hexp]
  rw [integral_mul_const, hmgf, ← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]

/-- The exponential e-variables are linearly independent modulo equality almost everywhere for the
standard Gaussian law [KF26, Appendix E.2.2]. The identity extends to the whole line by continuity,
and the exponentials `y ↦ exp (l y)` are distinct characters, hence linearly independent. -/
lemma eq_zero_of_sum_expEVar_ae_eq_zero (s : Finset ℝ) (a : ℝ → ℝ)
    (h : ∀ᵐ y ∂stdGaussianLaw.toMeasure, ∑ l ∈ s, a l * expEVar l y = 0) : ∀ l ∈ s, a l = 0 := by
  have hcont (l : ℝ) : Continuous (expEVar l) := by unfold expEVar; fun_prop
  have hvol : ∀ᵐ y, ∑ l ∈ s, a l * expEVar l y = 0 :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le h
  have hall : (fun y ↦ ∑ l ∈ s, a l * expEVar l y) = fun _ ↦ 0 :=
    (Continuous.ae_eq_iff_eq volume
      (continuous_finsetSum _ fun l _ ↦ continuous_const.mul (hcont l)) continuous_const).1 hvol
  -- the characters `y ↦ exp (l y)` of the additive group of the reals
  let χ (l : ℝ) : Multiplicative ℝ →* ℝ :=
    { toFun y := Real.exp (l * y.toAdd)
      map_one' := by simp
      map_mul' x y := by simp [mul_add, Real.exp_add] }
  have hχ : Function.Injective χ := fun l l' hll ↦ by
    simpa [χ] using DFunLike.congr_fun hll (Multiplicative.ofAdd 1)
  have hli := (linearIndependent_monoidHom (Multiplicative ℝ) ℝ).comp χ hχ
  intro l hl
  have hzero := linearIndependent_iff'.1 hli s (fun l ↦ a l * Real.exp (-(l ^ 2 / 2))) ?_ l hl
  · exact (mul_eq_zero.1 hzero).resolve_right (Real.exp_pos _).ne'
  · ext y
    have hy := congrFun hall y.toAdd
    simp only [expEVar, sub_eq_add_neg, Real.exp_add] at hy
    simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul, Pi.zero_apply]
    rw [← hy]
    exact Finset.sum_congr rfl fun l _ ↦ by simp [χ]; ring

/-- Sub-Gaussianity is not a finite-feature null [KF26, Appendix E.2.2]. -/
lemma not_isFiniteFeatureNull_subGaussianLaws : ¬ IsFiniteFeatureNull subGaussianLaws := by
  have hmem : stdGaussianLaw ∈ subGaussianLaws := gaussianReal_mem_subgaussianNull 1
  refine not_isFiniteFeatureNull_of_forall_sum_ae_eq_zero (E := expEVar) hmem
    (fun l ↦ by unfold expEVar; fun_prop) (fun l y ↦ (Real.exp_pos _).le)
    (fun l Q hQ ↦ mem_subGaussianLaws_iff.1 hQ l) lintegral_expEVar_stdGaussianLaw
    eq_zero_of_sum_expEVar_ae_eq_zero

/-- **Conditional sub-Gaussianity** [KF26, Example 6.3]. -/
theorem example_6_3 :
    subGaussianLaws.Nonempty ∧ IsCompact subGaussianLaws ∧
      (∀ t, MeasurableSet (localGraph (fun _ _ ↦ subGaussianLaws) t)) ∧
      ¬ IsLocallyDominated subGaussianLaws ∧ ¬ IsFiniteFeatureNull subGaussianLaws :=
  ⟨⟨stdGaussianLaw, gaussianReal_mem_subgaussianNull 1⟩, isCompact_setOf_mem_subgaussianNull 1,
    fun _ ↦ measurable_snd (isClosed_setOf_mem_subgaussianNull 1).measurableSet,
    not_isLocallyDominated_subGaussianLaws, not_isFiniteFeatureNull_subGaussianLaws⟩

end Khurana2026Test
