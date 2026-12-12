/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Khurana2026Test.KF2026.Defs
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.DiracProba
import Khurana2026Test.KF2026.BoundedMean
import Khurana2026Test.KF2026.PropositionE_1
import Khurana2026Test.KF2026.PropositionE_2
import LMLExplore.MeasureTheory.Measure.ProbabilityMeasure.Separable
import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.LowerSemicontinuousLintegral
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel

/-!
# Example 6.2: conditional first-order stochastic dominance

The observations are pairs `(x, z) ∈ [0, 1]²`, and the local set holds the laws whose first
marginal dominates the second in the first order: `P(x ≤ c) ≤ P(z ≤ c)` for every `c`
[KF26, Example 6.2]. The set is nonempty and compact, the graph of the constant correspondence is
Borel, and the set is neither locally dominated nor a finite-feature null [KF26, Appendix E.2.1].
The paper also notes that the set is convex.

The paper proves that the set is closed with the bounded continuous increasing functions. Here it is
closed because `P(x ≤ c) ≤ P(z ≤ c)` for every `c` exactly when `P(x < c) + P(c < z) ≤ 1` for every
`c`, the mass of two open sets.

## Main statements

* `isClosed_fosdLaws`: the local set is weakly closed.
* `not_isFiniteFeatureNull_fosdLaws`: the threshold e-variables `thresholdEVar c` are tight under
  the uniform law and linearly independent, so that the local set is not a finite-feature null.
* `example_6_2`: the claims of [KF26, Example 6.2].

## References

* [KF26] D. Khurana and R. Frongillo, *Test supermartingales are complete for locally defined
  sequential hypotheses*, version of August 30, 2026.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal unitInterval

namespace Khurana2026Test

/-- The laws on `[0, 1]²` whose first marginal dominates the second in the first order
[KF26, Example 6.2]. -/
def fosdLaws : Set (ProbabilityMeasure (unitInterval × unitInterval)) :=
  {Q | ∀ c : unitInterval, Q.toMeasure {p | p.1 ≤ c} ≤ Q.toMeasure {p | p.2 ≤ c}}

/-- For a law on `[0, 1]²`, dominance at the level `c` is a bound on the mass of `{x ≤ c}` and of
`{c < z}`. -/
lemma measure_fst_le_measure_snd_iff (Q : ProbabilityMeasure (I × I)) (A : Set (I × I)) (c : I) :
    Q.toMeasure A ≤ Q.toMeasure {p | p.2 ≤ c} ↔
      Q.toMeasure A + Q.toMeasure {p | c < p.2} ≤ 1 := by
  have hm : MeasurableSet {p : I × I | c < p.2} := measurableSet_lt measurable_const measurable_snd
  have hc : {p : I × I | p.2 ≤ c} = {p | c < p.2}ᶜ := by ext; simp
  rw [hc, prob_compl_eq_one_sub hm, ENNReal.le_sub_iff_add_le_right (measure_ne_top _ _)
    prob_le_one]

/-- The laws of `fosdLaws` satisfy the strict form `P(x < c) ≤ P(z ≤ c)` of the dominance, for every
`c`, and this form is equivalent, since `P(z ≤ c)` is continuous from the right. -/
lemma mem_fosdLaws_iff_forall_lt {Q : ProbabilityMeasure (I × I)} :
    Q ∈ fosdLaws ↔ ∀ c : I, Q.toMeasure {p | p.1 < c} ≤ Q.toMeasure {p | p.2 ≤ c} := by
  have hsub {c d : I} (hcd : c < d) : {p : I × I | p.1 ≤ c} ⊆ {p | p.1 < d} :=
    fun _ hp ↦ lt_of_le_of_lt hp hcd
  have hsub' (c : I) : {p : I × I | p.1 < c} ⊆ {p | p.1 ≤ c} :=
    fun _ (hp : _ < _) ↦ hp.le
  refine ⟨fun hQ c ↦ (measure_mono (hsub' c)).trans (hQ c), fun h c ↦ ?_⟩
  rcases eq_or_lt_of_le (le_top : c ≤ ⊤) with rfl | hc
  · simp
  obtain ⟨u, hu, hcu, hlim⟩ := exists_seq_strictAnti_tendsto' hc
  have hInter : {p : I × I | p.2 ≤ c} = ⋂ n, {p | p.2 ≤ u n} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun hp n ↦ hp.trans (hcu n).1.le, fun hp ↦ ge_of_tendsto' hlim hp⟩
  have htends := tendsto_measure_iInter_atTop (μ := Q.toMeasure)
    (s := fun n ↦ {p : I × I | p.2 ≤ u n})
    (fun n ↦ (measurableSet_le measurable_snd measurable_const).nullMeasurableSet)
    (fun m n hmn p hp ↦ le_trans hp (hu.antitone hmn)) ⟨0, measure_ne_top _ _⟩
  rw [← hInter] at htends
  exact ge_of_tendsto' htends fun n ↦ (measure_mono (hsub (hcu n).1)).trans (h (u n))

/-- Stochastic dominance is closed for the topology of weak convergence [KF26, Appendix E.2.1]. -/
lemma isClosed_fosdLaws : IsClosed fosdLaws := by
  have h : fosdLaws = ⋂ c : I, {Q : ProbabilityMeasure (I × I) |
      ∫⁻ p, ({p | p.1 < c}.indicator 1 p + {p | c < p.2}.indicator 1 p) ∂Q.toMeasure ≤ 1} := by
    ext Q
    simp only [mem_fosdLaws_iff_forall_lt, measure_fst_le_measure_snd_iff, mem_iInter,
      mem_ofPred_eq]
    refine forall_congr' fun c ↦ ?_
    have h1 : MeasurableSet {p : I × I | p.1 < c} :=
      measurableSet_lt measurable_fst measurable_const
    have h2 : MeasurableSet {p : I × I | c < p.2} :=
      measurableSet_lt measurable_const measurable_snd
    rw [lintegral_add_left (measurable_one.indicator h1), lintegral_indicator_one h1,
      lintegral_indicator_one h2]
  rw [h]
  refine isClosed_iInter fun c ↦ TauCeti.isClosed_setOfPred_lintegral_le_probabilityMeasure ?_ 1
  exact ((isOpen_lt continuous_fst continuous_const).lowerSemicontinuous_indicator zero_le).add
    ((isOpen_lt continuous_const continuous_snd).lowerSemicontinuous_indicator zero_le)

/-- The point masses on the diagonal of `[0, 1]²` are in the local set. -/
lemma diracProba_mem_fosdLaws (x : I) : diracProba (x, x) ∈ fosdLaws := by
  intro c
  have h1 : MeasurableSet {p : I × I | p.1 ≤ c} := measurableSet_le measurable_fst measurable_const
  have h2 : MeasurableSet {p : I × I | p.2 ≤ c} := measurableSet_le measurable_snd measurable_const
  simp [toMeasure_diracProba, Measure.dirac_apply' _ h1, Measure.dirac_apply' _ h2, indicator]

/-- The **threshold e-variable** `1 + 1{x ≤ c} - 1{z ≤ c}` of [KF26, Appendix E.2.1], for `η = 1`,
written `1{x ≤ c} + 1{c < z}`. -/
noncomputable def thresholdEVar (c : I) (p : I × I) : ℝ :=
  {p | p.1 ≤ c}.indicator 1 p + {p | c < p.2}.indicator 1 p

lemma measurable_thresholdEVar (c : I) : Measurable (thresholdEVar c) :=
  (measurable_one.indicator (measurableSet_le measurable_fst measurable_const)).add
    (measurable_one.indicator (measurableSet_lt measurable_const measurable_snd))

lemma thresholdEVar_nonneg (c : I) (p : I × I) : 0 ≤ thresholdEVar c p :=
  add_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    (indicator_nonneg (fun _ _ ↦ zero_le_one) _)

/-- The mean of a threshold e-variable. -/
lemma lintegral_thresholdEVar (c : I) (μ : Measure (I × I)) :
    ∫⁻ p, ENNReal.ofReal (thresholdEVar c p) ∂μ = μ {p | p.1 ≤ c} + μ {p | c < p.2} := by
  have h1 : MeasurableSet {p : I × I | p.1 ≤ c} := measurableSet_le measurable_fst measurable_const
  have h2 : MeasurableSet {p : I × I | c < p.2} := measurableSet_lt measurable_const measurable_snd
  have h (p : I × I) : ENNReal.ofReal (thresholdEVar c p) =
      {p | p.1 ≤ c}.indicator 1 p + {p | c < p.2}.indicator 1 p := by
    simp only [thresholdEVar, indicator]
    split_ifs <;> norm_num
  simp_rw [h]
  rw [lintegral_add_left (measurable_one.indicator h1), lintegral_indicator_one h1,
    lintegral_indicator_one h2]

/-- The **uniform law** on `[0, 1]²`. -/
noncomputable def uniformSquare : ProbabilityMeasure (I × I) :=
  ⟨(volume : Measure I).prod volume, inferInstance⟩

/-- The threshold e-variables have mean `1` under the uniform law. -/
lemma measure_uniformSquare (c : I) :
    uniformSquare.toMeasure {p | p.1 ≤ c} + uniformSquare.toMeasure {p | c < p.2} = 1 := by
  have h1 : {p : I × I | p.1 ≤ c} = Iic c ×ˢ univ := by ext; simp
  have h2 : {p : I × I | c < p.2} = univ ×ˢ Ioi c := by ext; simp
  change ((volume : Measure I).prod volume) _ + ((volume : Measure I).prod volume) _ = 1
  rw [h1, h2, Measure.prod_prod, Measure.prod_prod, unitInterval.volume_Iic,
    unitInterval.volume_Ioi, measure_univ, mul_one, one_mul,
    ← ENNReal.ofReal_add c.prop.1 (by linarith [c.prop.2])]
  simp

lemma uniformSquare_mem_fosdLaws : uniformSquare ∈ fosdLaws := fun c ↦
  (measure_fst_le_measure_snd_iff _ _ c).2 (measure_uniformSquare c).le

/-- A property that holds almost everywhere on `[0, 1]` holds at some point of every nonempty open
interval. -/
lemma exists_mem_Ioo_of_ae {p : I → Prop} (h : ∀ᵐ x, p x) {a b : I} (hab : a < b) :
    ∃ x ∈ Ioo a b, p x := by
  refine Measure.exists_mem_of_measure_ne_zero_of_ae (μ := volume) ?_ (ae_restrict_of_ae h)
  rw [unitInterval.volume_Ioo]
  simpa using hab

/-- The threshold e-variables are linearly independent modulo equality almost everywhere for the
uniform law [KF26, Appendix E.2.1]. -/
lemma eq_zero_of_sum_thresholdEVar_ae_eq_zero (s : Finset (Ioo (0 : I) 1)) (a : Ioo (0 : I) 1 → ℝ)
    (h : ∀ᵐ p ∂uniformSquare.toMeasure, ∑ c ∈ s, a c * thresholdEVar c p = 0) :
    ∀ c ∈ s, a c = 0 := by
  intro c hc
  -- two points `x < c < x'` that the other thresholds do not separate, with the same second
  -- coordinate `z`
  have hleft : ∀ᶠ x in 𝓝[<] (c : I), ∀ i ∈ s, (i : I) < c → (i : I) < x :=
    (eventually_all_finset s).2 fun i _ ↦ by
      by_cases hi : (i : I) < c
      · filter_upwards [Ioo_mem_nhdsLT hi] with x hx _ using hx.1
      · exact .of_forall fun _ h ↦ absurd h hi
  have hright : ∀ᶠ x in 𝓝[>] (c : I), ∀ i ∈ s, (c : I) < i → x < (i : I) :=
    (eventually_all_finset s).2 fun i _ ↦ by
      by_cases hi : (c : I) < i
      · filter_upwards [Ioo_mem_nhdsGT hi] with x hx _ using hx.2
      · exact .of_forall fun _ h ↦ absurd h hi
  obtain ⟨l, hl, hlc⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' c.prop.1).1 hleft
  obtain ⟨u, hu, hcu⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' c.prop.2).1 hright
  have hprod := Measure.ae_ae_of_ae_prod h
  obtain ⟨x, hx, hxz⟩ := exists_mem_Ioo_of_ae hprod hl
  obtain ⟨x', hx', hxz'⟩ := exists_mem_Ioo_of_ae hprod hu
  obtain ⟨z, hz, hz'⟩ := (hxz.and hxz').exists
  have hne {i : Ioo (0 : I) 1} (hic : (i : I) ≠ c) : i ≠ c := fun h ↦ hic (congrArg _ h)
  have hdiff (i) (hi : i ∈ s) : a i * thresholdEVar i (x, z) - a i * thresholdEVar i (x', z) =
      if i = c then a c else 0 := by
    rw [← mul_sub]
    simp only [thresholdEVar, indicator, mem_ofPred_eq, Pi.one_apply, add_sub_add_right_eq_sub]
    rcases lt_trichotomy (i : I) c with hic | hic | hic
    · have h1 := hlc hx i hi hic
      rw [ite_eq_right h1.not_ge, ite_eq_right (hic.trans hx'.1).not_ge,
        ite_eq_right (hne hic.ne)]
      simp
    · obtain rfl := Subtype.ext hic
      rw [ite_eq_left hx.2.le, ite_eq_right hx'.1.not_ge, ite_eq_left rfl]
      simp
    · have h1 := hcu hx' i hi hic
      rw [ite_eq_left (hx.2.trans hic).le, ite_eq_left h1.le, ite_eq_right (hne hic.ne')]
      simp
  have hsum := Finset.sum_congr rfl hdiff
  rw [Finset.sum_sub_distrib, hz, hz', Finset.sum_ite_eq' s c, ite_eq_left hc] at hsum
  simpa using hsum.symm

/-- Stochastic dominance is not a finite-feature null [KF26, Appendix E.2.1]. -/
lemma not_isFiniteFeatureNull_fosdLaws : ¬ IsFiniteFeatureNull fosdLaws := by
  have : Infinite (Ioo (0 : I) 1) := (Ioo_infinite zero_lt_one).to_subtype
  refine not_isFiniteFeatureNull_of_forall_sum_ae_eq_zero (Q₀ := uniformSquare)
    (E := fun c : Ioo (0 : I) 1 ↦ thresholdEVar c) uniformSquare_mem_fosdLaws
    (fun c ↦ measurable_thresholdEVar c) (fun c ↦ thresholdEVar_nonneg c) (fun c Q hQ ↦ ?_)
    (fun c ↦ ?_) eq_zero_of_sum_thresholdEVar_ae_eq_zero
  · rw [lintegral_thresholdEVar]
    exact (measure_fst_le_measure_snd_iff _ _ _).1 (hQ c)
  · rw [lintegral_thresholdEVar, measure_uniformSquare]

/-- **Conditional first-order stochastic dominance** [KF26, Example 6.2]. -/
theorem example_6_2 :
    fosdLaws.Nonempty ∧ IsCompact fosdLaws ∧
      (∀ t, MeasurableSet (localGraph (fun _ _ ↦ fosdLaws) t)) ∧
      ¬ IsLocallyDominated fosdLaws ∧ ¬ IsFiniteFeatureNull fosdLaws := by
  have : Uncountable I := by
    rw [← not_countable_iff, countable_coe_iff]
    exact fun h ↦ (Cardinal.mk_Icc_real zero_lt_one ▸ Cardinal.aleph0_lt_continuum).not_ge
      (Cardinal.le_aleph0_iff_set_countable.2 h)
  refine ⟨⟨_, diracProba_mem_fosdLaws 0⟩, isClosed_fosdLaws.isCompact,
    fun t ↦ measurable_snd isClosed_fosdLaws.measurableSet, ?_, not_isFiniteFeatureNull_fosdLaws⟩
  refine not_isLocallyDominated_of_uncountable (Q := fun x : I ↦ diracProba (x, x))
    diracProba_mem_fosdLaws (B := fun x ↦ {(x, x)}) (fun _ ↦ measurableSet_singleton _)
    (fun x y hxy ↦ ?_) fun x ↦ ?_
  · simpa [Function.onFun] using hxy
  · simp [toMeasure_diracProba]

end Khurana2026Test
