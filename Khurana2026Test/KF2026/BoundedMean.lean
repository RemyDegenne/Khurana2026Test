/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Khurana2026Test.KF2026.Defs
public import Mathlib.MeasureTheory.Measure.DiracProba
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import Khurana2026Test.KF2026.PropositionE_1
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# The bounded conditional mean model

The laws on `[0, 1]` with mean `m`, the running example of [KF26, §2.2], and the facts about them
that the examples of [KF26] share: integrals against two-point laws, weak continuity of the mean,
compactness, and nondomination.

## Main definitions

* `twoPointLaw p x y`: the law `p δ_x + (1 - p) δ_y`, for `p ∈ [0, 1]`.

## Main statements

* `isCompact_setOf_mean_mem`: the laws on `[0, 1]` with mean in a closed set form a compact set.
* `not_isLocallyDominated_boundedMeanLaws`: the laws on `[0, 1]` with mean `m ∈ (0, 1)` are not
  dominated by one σ-finite measure [KF26, Appendix E.2].

## References

* [KF26] D. Khurana and R. Frongillo, *Test supermartingales are complete for locally defined
  sequential hypotheses*, version of August 30, 2026.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal unitInterval

namespace Khurana2026Test

section TwoPointLaw

variable {Y : Type*} [MeasurableSpace Y]

/-- Nonnegative reals with sum `1` have sum `1` in `ℝ≥0∞`. -/
lemma ofReal_add_ofReal_eq_one {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ENNReal.ofReal a + ENNReal.ofReal b = 1 := by
  rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]

/-- The integral against a convex combination of two laws. -/
lemma integral_convexComb {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {P Q : ProbabilityMeasure Y} {f : Y → ℝ} (hP : Integrable f P.toMeasure)
    (hQ : Integrable f Q.toMeasure) :
    ∫ y, f y ∂(ProbabilityMeasure.convexComb
        (ofReal_add_ofReal_eq_one ha hb hab) P Q).toMeasure =
      a * ∫ y, f y ∂P.toMeasure + b * ∫ y, f y ∂Q.toMeasure := by
  rw [ProbabilityMeasure.toMeasure_convexComb,
    integral_add_measure (hP.smul_measure ENNReal.ofReal_ne_top)
      (hQ.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]

/-- The measure of a point mass. -/
lemma toMeasure_diracProba (x : Y) : (diracProba x).toMeasure = Measure.dirac x := rfl

/-- The **two-point law** `p δ_x + (1 - p) δ_y`, for `p ∈ [0, 1]`. -/
noncomputable def twoPointLaw (p : I) (x y : Y) : ProbabilityMeasure Y :=
  ProbabilityMeasure.convexComb
    (ofReal_add_ofReal_eq_one (unitInterval.nonneg p) (unitInterval.one_sub_nonneg p)
      (add_sub_cancel (p : ℝ) 1))
    (diracProba x) (diracProba y)

variable [MeasurableSingletonClass Y]

/-- The integral against a two-point law. -/
lemma integral_twoPointLaw (p : I) (x y : Y) (f : Y → ℝ) :
    ∫ z, f z ∂(twoPointLaw p x y).toMeasure = p * f x + (1 - p) * f y := by
  rw [twoPointLaw, integral_convexComb (unitInterval.nonneg p) (unitInterval.one_sub_nonneg p)
    (add_sub_cancel (p : ℝ) 1) (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  simp [toMeasure_diracProba]

/-- The Lebesgue integral against a two-point law. -/
lemma lintegral_twoPointLaw (p : I) (x y : Y) (f : Y → ℝ≥0∞) :
    ∫⁻ z, f z ∂(twoPointLaw p x y).toMeasure =
      ENNReal.ofReal p * f x + ENNReal.ofReal (1 - p) * f y := by
  simp [twoPointLaw, ProbabilityMeasure.toMeasure_convexComb, toMeasure_diracProba]

end TwoPointLaw

/-- The identity of `[0, 1]` is integrable for every law. -/
lemma integrable_coe_unitInterval (Q : ProbabilityMeasure I) :
    Integrable (fun y : I ↦ (y : ℝ)) Q.toMeasure :=
  continuous_subtypeVal.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The mean is a continuous function of the law on `[0, 1]`. -/
lemma continuous_mean_unitInterval :
    Continuous fun Q : ProbabilityMeasure I ↦ ∫ y, (y : ℝ) ∂Q.toMeasure :=
  ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_, continuous_subtypeVal⟩ : C(I, ℝ))

/-- The laws on `[0, 1]` with mean in a closed set form a compact set. -/
lemma isCompact_setOf_mean_mem {s : Set ℝ} (hs : IsClosed s) :
    IsCompact {Q : ProbabilityMeasure I | ∫ y, (y : ℝ) ∂Q.toMeasure ∈ s} :=
  (hs.preimage continuous_mean_unitInterval).isCompact

/-- The laws on `[0, 1]` with mean `m` form a compact set [KF26, Example 6.1]. -/
lemma isCompact_boundedMeanLaws (m : ℝ) : IsCompact (boundedMeanLaws m) :=
  isCompact_setOf_mean_mem isClosed_singleton

/-- The point mass at `x ∈ [0, 1]` has mean `x`. -/
lemma diracProba_mem_boundedMeanLaws (x : I) : diracProba x ∈ boundedMeanLaws x := by
  simp [boundedMeanLaws, toMeasure_diracProba]

/-- An affine function of slope `l` with value `a` at `m` has mean `a` under the laws with mean
`m`. -/
lemma integral_add_mul_sub {m : ℝ} {Q : ProbabilityMeasure I} (hQ : Q ∈ boundedMeanLaws m)
    (a l : ℝ) : ∫ y : I, (a + l * ((y : ℝ) - m)) ∂Q.toMeasure = a := by
  have hi := integrable_coe_unitInterval Q
  have hi' : Integrable (fun y : I ↦ (y : ℝ) - m) Q.toMeasure := hi.sub (integrable_const _)
  have hQ' : ∫ y, (y : ℝ) ∂Q.toMeasure = m := hQ
  rw [integral_add (integrable_const _) (hi'.const_mul _), integral_const_mul,
    integral_sub hi (integrable_const _), hQ']
  simp

/-- There is a law on `[0, 1]` with mean `m ∈ [0, 1]`. -/
lemma boundedMeanLaws_nonempty {m : ℝ} (hm : m ∈ Icc 0 1) : (boundedMeanLaws m).Nonempty :=
  ⟨_, diracProba_mem_boundedMeanLaws ⟨m, hm⟩⟩

/-- A convex combination of a law with mean `x` and of a law with mean `y` has the combination of
`x` and `y` as mean. -/
lemma convexComb_mem_boundedMeanLaws {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    {P Q : ProbabilityMeasure I} (hP : P ∈ boundedMeanLaws x) (hQ : Q ∈ boundedMeanLaws y) :
    ProbabilityMeasure.convexComb (ofReal_add_ofReal_eq_one ha hb hab) P Q ∈
      boundedMeanLaws (a * x + b * y) := by
  simp only [boundedMeanLaws, mem_ofPred_eq] at hP hQ ⊢
  rw [integral_convexComb ha hb hab (integrable_coe_unitInterval P) (integrable_coe_unitInterval Q),
    hP, hQ]

/-- **Bounded conditional means are not locally dominated** [KF26, Appendix E.2]: the laws with mean
`m` contain `Q_x = p_x δ_x + (1 - p_x) δ_1`, with `p_x = (1 - m) / (1 - x)`, for every
`x ∈ [0, m)`. -/
lemma not_isLocallyDominated_boundedMeanLaws {m : ℝ} (hm : m ∈ Ioo 0 1) :
    ¬ IsLocallyDominated (boundedMeanLaws m) := by
  have hx1 (x : Ioo 0 m) : 0 < 1 - (x : ℝ) := by linarith [x.prop.2, hm.2]
  have hp (x : Ioo 0 m) : (1 - m) / (1 - x) ∈ I :=
    ⟨div_nonneg (by linarith [hm.2]) (hx1 x).le, (div_le_one (hx1 x)).2 (by linarith [x.prop.2])⟩
  have hx (x : Ioo 0 m) : (x : ℝ) ∈ I := ⟨x.prop.1.le, by linarith [hx1 x]⟩
  have : Uncountable (Ioo 0 m) := by
    rw [← not_countable_iff, countable_coe_iff]
    exact fun h ↦ (Cardinal.mk_Ioo_real hm.1 ▸ Cardinal.aleph0_lt_continuum).not_ge
      (Cardinal.le_aleph0_iff_set_countable.2 h)
  refine not_isLocallyDominated_of_uncountable
    (Q := fun x : Ioo 0 m ↦ twoPointLaw ⟨_, hp x⟩ ⟨x, hx x⟩ 1)
    (B := fun x ↦ {⟨x, hx x⟩}) (fun x ↦ ?_) (fun x ↦ measurableSet_singleton _)
    (fun x y hxy ↦ ?_) fun x ↦ ?_
  · simp only [boundedMeanLaws, mem_ofPred_eq, integral_twoPointLaw]
    have := (hx1 x).ne'
    simp only [Icc.coe_one]
    field_simp
    ring
  · simpa [Function.onFun, Subtype.ext_iff] using hxy
  · have hpos : 0 < (1 - m) / (1 - x) := div_pos (by linarith [hm.2]) (hx1 x)
    rw [← lintegral_indicator_one (measurableSet_singleton _), lintegral_twoPointLaw]
    simp [hpos]

end Khurana2026Test
