/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Khurana2026Test.ForLMLExplore.MeasureTheory.Constructions.Polish.SemiAnalytic
public import Khurana2026Test.ForLMLExplore.MeasureTheory.Measure.ProbabilityMeasure.Polish
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.Probability.Kernel.MeasurableLIntegral
public import TauCeti.MeasureTheory.MeasurableSpace.Analytic
public import TauCeti.MeasureTheory.MeasurableSpace.Uniformization
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-!
# Integrals of upper semianalytic functions

Let `X` and `Y` be Polish spaces. For `f : X × Y → [0, ∞]` upper semianalytic, the integral
`∫ f (x, y) Q(dy)` is upper semianalytic, jointly in the point `x` and the law `Q`, where the laws
on `Y` carry the topology of weak convergence [BS96, Proposition 7.48].

The proof starts with the mass `Q {y | (x, y) ∈ A}` of the sections of an analytic set `A`. Write
`A` as the range of a continuous `g : Z → X × Y` on a Polish space `Z`. By the Jankov–von Neumann
theorem, the mass exceeds `c` exactly when some law on `Y × Z` with first marginal `Q` gives mass
more than `c` to the pairs `(y, z)` with `g z = (x, y)`. This is the projection of a Borel set,
since the laws on `Y × Z` form a Polish space. For a function `f`, the mass of the region
`{(y, t) | n t < f (x, y)}` for the product of `Q` and of the uniform law on `[0, 1]` is
`n⁻¹ ∫ min n (f (x, y)) Q(dy)`, and the integral of `f` is the supremum over `n` of the integrals of
the truncations `min n f`.

## Main statements

* `MeasureTheory.UpperSemiAnalytic.nullMeasurable`: upper semianalytic functions are null
  measurable for every s-finite measure.
* `MeasureTheory.AnalyticSet.upperSemiAnalytic_measure_prodMk_left`: the mass that a law gives to
  the sections of an analytic set is upper semianalytic.
* `MeasureTheory.UpperSemiAnalytic.lintegral_probabilityMeasure`,
  `MeasureTheory.UpperSemiAnalytic.lintegral_kernel`: the integral of an upper semianalytic function
  against a law, and against a Markov kernel, is upper semianalytic.
* `MeasureTheory.UpperSemiAnalytic.lintegral_prod_right`,
  `MeasureTheory.AnalyticSet.upperSemiAnalytic_measure_prodMk_left_sfinite`: the same for a fixed
  s-finite measure, such as the Lebesgue measure.

## References

* [BS96] D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete-Time Case*,
  Athena Scientific, 1996.
* [KF26] D. Khurana and R. Frongillo, *Test supermartingales are complete for locally defined
  sequential hypotheses*, version of August 30, 2026.
-/

@[expose] public section

open ProbabilityTheory Set TopologicalSpace
open scoped ENNReal

namespace MeasureTheory

/-- An upper semianalytic function is null measurable for every s-finite measure. -/
lemma UpperSemiAnalytic.nullMeasurable {α β : Type*} [TopologicalSpace α] [T2Space α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [LinearOrder β] [TopologicalSpace β]
    [OrderTopology β] [SecondCountableTopology β] [MeasurableSpace β] [BorelSpace β] {f : α → β}
    (hf : UpperSemiAnalytic f) (μ : Measure α) [SFinite μ] : NullMeasurable f μ := by
  obtain rfl : _ = MeasurableSpace.generateFrom (range Ioi) :=
    (BorelSpace.measurable_eq (α := β)).trans (borel_eq_generateFrom_Ioi β)
  refine nullMeasurable_generateFrom ?_
  rintro _ ⟨c, rfl⟩
  exact (hf c).nullMeasurableSet μ

variable {X Y : Type*} [TopologicalSpace X] [PolishSpace X]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The evaluation `(x, Q) ↦ Q {y | (x, y) ∈ s}` is measurable for a measurable `s`. -/
lemma measurable_probabilityMeasure_prodMk_left {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {s : Set (X × Y)} (hs : MeasurableSet s) :
    Measurable fun p : X × ProbabilityMeasure Y ↦ p.2.toMeasure (Prod.mk p.1 ⁻¹' s) := by
  let κ : Kernel (X × ProbabilityMeasure Y) Y :=
    ⟨fun p ↦ p.2.toMeasure, measurable_subtypeVal.comp measurable_snd⟩
  have : IsMarkovKernel κ := ⟨fun p ↦ inferInstanceAs (IsProbabilityMeasure p.2.toMeasure)⟩
  have hs' : MeasurableSet {q : (X × ProbabilityMeasure Y) × Y | (q.1.1, q.2) ∈ s} :=
    (measurable_fst.fst.prodMk measurable_snd) hs
  exact κ.measurable_kernel_prodMk_left hs'

/-- The image of a law by a measurable map depends measurably on the law, for the Giry
σ-algebras. -/
lemma ProbabilityMeasure.measurable_map {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {g : X → Y} (hg : Measurable g) : Measurable fun Q : ProbabilityMeasure X ↦ Q.map g :=
  ((Measure.measurable_map g hg).comp measurable_subtypeVal).subtype_mk

/-- The product with a fixed law depends measurably on the law, for the Giry σ-algebras. -/
lemma ProbabilityMeasure.measurable_prod_const {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (U : ProbabilityMeasure Y) :
    Measurable fun Q : ProbabilityMeasure X ↦ Q.prod U :=
  (measurable_fun_prod.comp (measurable_id.prodMk measurable_const)).subtype_mk

/-- The mass that a law `Q` gives to the section at `x` of the range of a continuous `f` on a Polish
space `Z` exceeds `c` exactly when some law on `Y × Z` with first marginal `Q` gives mass more than
`c` to the parameters `z` of the points `(x, y) = f z`. -/
lemma lt_measure_prodMk_left_range_iff {Z : Type*} [TopologicalSpace Z] [PolishSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {f : Z → X × Y} (hf : Continuous f) (x : X)
    (Q : ProbabilityMeasure Y) (c : ℝ≥0∞) :
    c < Q.toMeasure (Prod.mk x ⁻¹' range f) ↔
      ∃ R : ProbabilityMeasure (Y × Z), R.map Prod.fst = Q ∧
        c < R.toMeasure {p | f p.2 = (x, p.1)} := by
  have hC : IsClosed {p : Y × Z | f p.2 = (x, p.1)} :=
    isClosed_eq (hf.comp continuous_snd) (continuous_const.prodMk continuous_fst)
  refine ⟨fun h ↦ ?_, fun ⟨R, hR, h⟩ ↦ ?_⟩
  · obtain ⟨y, z, hz⟩ := nonempty_of_measure_ne_zero (zero_le.trans_lt h).ne'
    have : Nonempty Z := ⟨z⟩
    obtain ⟨φ, hφ, hφC⟩ := hC.analyticSet.exists_measurable_ae_uniformization Q.toMeasure
    have hm : Measurable fun y ↦ (y, φ y) := measurable_id.prodMk hφ
    refine ⟨Q.map fun y ↦ (y, φ y), ?_, h.trans_le ?_⟩
    · apply ProbabilityMeasure.toMeasure_injective
      rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
        Measure.map_map measurable_fst hm]
      exact Measure.map_id
    · rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hm hC.measurableSet]
      refine measure_mono_ae ?_
      filter_upwards [hφC] with y hy ⟨z, hz⟩
      exact hy ⟨(y, z), hz, rfl⟩
  · have hA : AnalyticSet (Prod.mk x ⁻¹' range f) :=
      (analyticSet_range_of_polishSpace hf).preimage (Continuous.prodMk_right x)
    refine h.trans_le ?_
    rw [← hR, ProbabilityMeasure.toMeasure_map,
      Measure.map_apply₀ measurable_fst.aemeasurable (hA.nullMeasurableSet _)]
    exact measure_mono fun p hp ↦ ⟨p.2, hp⟩

/-- The mass that a law gives to the sections of an analytic set is upper semianalytic, jointly in
the point and the law [BS96, Proposition 7.48]. -/
lemma AnalyticSet.upperSemiAnalytic_measure_prodMk_left {A : Set (X × Y)} (hA : AnalyticSet A) :
    UpperSemiAnalytic fun p : X × ProbabilityMeasure Y ↦
      p.2.toMeasure (Prod.mk p.1 ⁻¹' A) := by
  borelize X
  obtain ⟨Z, _, _, f, hf, rfl⟩ := analyticSet_iff_exists_polishSpace_range.1 hA
  borelize Z
  intro c
  have hC : MeasurableSet {q : X × (Y × Z) | f q.2.2 = (q.1, q.2.1)} :=
    (isClosed_eq (hf.comp continuous_snd.snd)
      (continuous_fst.prodMk continuous_snd.fst)).measurableSet
  have h1 : Measurable fun p : (X × ProbabilityMeasure Y) × ProbabilityMeasure (Y × Z) ↦
      p.2.toMeasure {q | f q.2 = (p.1.1, q.1)} :=
    (measurable_probabilityMeasure_prodMk_left hC).comp
      (measurable_fst.fst.prodMk measurable_snd)
  have h2 : MeasurableSet {p : (X × ProbabilityMeasure Y) × ProbabilityMeasure (Y × Z) |
      p.2.map Prod.fst = p.1.2} :=
    measurableSet_eq_fun ((ProbabilityMeasure.measurable_map measurable_fst).comp measurable_snd)
      measurable_fst.snd
  convert (h2.inter (h1 (measurableSet_Ioi (a := c)))).analyticSet.image_fst using 1
  ext ⟨x, Q⟩
  rw [mem_ofPred_eq, lt_measure_prodMk_left_range_iff hf]
  simp

/-- The uniform law gives to the `t ∈ [0, 1]` with `n t < a` the mass `min n a / n`. -/
lemma natCast_mul_volume_unitInterval_lt (n : ℕ) (a : ℝ≥0∞) :
    n * volume {t : unitInterval | ENNReal.ofReal (n * t) < a} = min (n : ℝ≥0∞) a := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases le_or_gt (n : ℝ≥0∞) a with h | h
  · have h1 : volume {t : unitInterval | ENNReal.ofReal (n * t) < a} = 1 := by
      refine le_antisymm prob_le_one ?_
      calc (1 : ℝ≥0∞) = volume (Iio (1 : unitInterval)) := by simp
        _ ≤ _ := by
          refine measure_mono fun t (ht : t < 1) ↦ lt_of_lt_of_le ?_ h
          rw [← ENNReal.ofReal_natCast n, ENNReal.ofReal_lt_ofReal_iff hn']
          exact mul_lt_of_lt_one_right hn' ht
    rw [h1, mul_one, min_eq_left h]
  · have ha : a ≠ ∞ := (h.trans (ENNReal.natCast_lt_top n)).ne
    have ha' : a.toReal / n ∈ unitInterval := by
      refine ⟨by positivity, (div_le_one hn').2 ?_⟩
      simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top n) h.le
    have h1 : {t : unitInterval | ENNReal.ofReal (n * t) < a} = Iio ⟨a.toReal / n, ha'⟩ := by
      ext t
      rw [mem_ofPred_eq, ENNReal.ofReal_lt_iff_lt_toReal (mul_nonneg hn'.le t.property.1) ha,
        mem_Iio, ← Subtype.coe_lt_coe, lt_div_iff₀ hn', mul_comm]
    rw [h1, unitInterval.volume_Iio, min_eq_right h.le, ← ENNReal.ofReal_natCast n,
      ← ENNReal.ofReal_mul hn'.le, mul_div_cancel₀ _ hn'.ne', ENNReal.ofReal_toReal ha]

/-- **Integration preserves upper semianalytic functions** [BS96, Proposition 7.48],
[KF26, Lemma C.3]: for `f` upper
semianalytic with values in `[0, ∞]`, the integral `∫ f (x, y) Q(dy)` is upper semianalytic, jointly
in the point `x` and the law `Q`. -/
lemma UpperSemiAnalytic.lintegral_probabilityMeasure {f : X × Y → ℝ≥0∞}
    (hf : UpperSemiAnalytic f) :
    UpperSemiAnalytic fun p : X × ProbabilityMeasure Y ↦ ∫⁻ y, f (p.1, y) ∂p.2.toMeasure := by
  borelize X
  let U : ProbabilityMeasure unitInterval := ⟨volume, inferInstance⟩
  -- The part of the region under the graph of `f` below the level `n`, with heights in `[0, 1]`.
  have hA (n : ℕ) : AnalyticSet
      {q : X × (Y × unitInterval) | ENNReal.ofReal (n * q.2.2) < f (q.1, q.2.1)} :=
    (hf.comp_continuous (g := fun q : X × (Y × unitInterval) ↦ (q.1, q.2.1))
      (by fun_prop)).analyticSet_lt (by fun_prop)
  have hG : Measurable fun p : X × ProbabilityMeasure Y ↦ (p.1, p.2.prod U) :=
    measurable_fst.prodMk ((ProbabilityMeasure.measurable_prod_const U).comp measurable_snd)
  have hn (n : ℕ) : UpperSemiAnalytic fun p : X × ProbabilityMeasure Y ↦
      (n : ℝ≥0∞) * (p.2.prod U).toMeasure
        {q | ENNReal.ofReal (n * q.2) < f (p.1, q.1)} :=
    ((hA n).upperSemiAnalytic_measure_prodMk_left.comp_measurable hG).ennreal_mul_left
      measurable_const
  convert UpperSemiAnalytic.iSup hn using 2 with p
  obtain ⟨x, Q⟩ := p
  have hfx : AEMeasurable (fun y ↦ f (x, y)) Q.toMeasure :=
    ((hf.comp_continuous (Continuous.prodMk_right x)).nullMeasurable _).aemeasurable
  have hint (n : ℕ) : (n : ℝ≥0∞) * (Q.prod U).toMeasure
      {q | ENNReal.ofReal (n * q.2) < f (x, q.1)} =
        ∫⁻ y, min (n : ℝ≥0∞) (f (x, y)) ∂Q.toMeasure := by
    have hS : AnalyticSet {q : Y × unitInterval | ENNReal.ofReal (n * q.2) < f (x, q.1)} :=
      (hA n).preimage (Continuous.prodMk_right x)
    rw [ProbabilityMeasure.toMeasure_prod, Measure.prod_apply₀ (hS.nullMeasurableSet _),
      ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top n)]
    exact lintegral_congr fun y ↦ natCast_mul_volume_unitInterval_lt n (f (x, y))
  simp_rw [hint]
  rw [← lintegral_iSup' (fun n ↦ aemeasurable_const.min hfx)
    (ae_of_all _ fun y m n hmn ↦ min_le_min_right _ (Nat.cast_le.2 hmn))]
  refine lintegral_congr fun y ↦ ?_
  rw [← iSup_inf_eq, ENNReal.iSup_natCast, top_inf_eq]

/-- The integral of an upper semianalytic function against a Markov kernel is upper semianalytic
[BS96, Proposition 7.48]. -/
lemma UpperSemiAnalytic.lintegral_kernel [MeasurableSpace X] [BorelSpace X] {f : X × Y → ℝ≥0∞}
    (hf : UpperSemiAnalytic f) (κ : Kernel X Y) [IsMarkovKernel κ] :
    UpperSemiAnalytic fun x ↦ ∫⁻ y, f (x, y) ∂κ x :=
  hf.lintegral_probabilityMeasure.comp_measurable
    (g := fun x ↦ (x, (⟨κ x, inferInstance⟩ : ProbabilityMeasure Y)))
    (measurable_id.prodMk κ.measurable.subtype_mk)

/-- The integral of an upper semianalytic function over one of its two variables, against an
s-finite measure, is upper semianalytic. -/
lemma UpperSemiAnalytic.lintegral_prod_right {f : X × Y → ℝ≥0∞} (hf : UpperSemiAnalytic f)
    (ν : Measure Y) [SFinite ν] : UpperSemiAnalytic fun x ↦ ∫⁻ y, f (x, y) ∂ν := by
  rcases eq_or_ne ν 0 with rfl | hν
  · simpa using upperSemiAnalytic_const (0 : ℝ≥0∞)
  have : NeZero ν := ⟨hν⟩
  -- `ν` has a density `g` with respect to a probability measure `ν.toFinite`
  let g : Y → ℝ≥0∞ := ν.rnDeriv ν.toFinite
  have hg : Measurable g := Measure.measurable_rnDeriv _ _
  have hfg : UpperSemiAnalytic fun p : X × Y ↦ g p.2 * f p := by
    borelize X
    exact hf.ennreal_mul_left (hg.comp measurable_snd)
  let Q : ProbabilityMeasure Y := ⟨ν.toFinite, inferInstance⟩
  convert hfg.lintegral_probabilityMeasure.comp_continuous (g := fun x ↦ (x, Q))
    (Continuous.prodMk_left Q) using 2 with x
  have hfx : AEMeasurable (fun y ↦ f (x, y)) ν.toFinite :=
    ((hf.comp_continuous (Continuous.prodMk_right x)).nullMeasurable _).aemeasurable
  change _ = ∫⁻ y, (g * fun y ↦ f (x, y)) y ∂ν.toFinite
  rw [← lintegral_withDensity_eq_lintegral_mul₀ hg.aemeasurable hfx,
    Measure.withDensity_rnDeriv_eq _ _ (absolutelyContinuous_toFinite ν)]

omit [PolishSpace X] in
/-- A function that is constant on an analytic set and `0` outside is upper semianalytic
[KF26, Lemma C.1]. -/
lemma AnalyticSet.upperSemiAnalytic_indicator_const {A : Set X} (hA : AnalyticSet A) (b : ℝ≥0∞) :
    UpperSemiAnalytic (A.indicator fun _ ↦ b) := by
  intro c
  by_cases hc : c < b
  · convert hA using 1
    ext x
    by_cases hx : x ∈ A <;> simp [hx, hc]
  · convert analyticSet_empty using 1
    ext x
    by_cases hx : x ∈ A <;> simp [hx, hc]

/-- The mass that an s-finite measure gives to the sections of an analytic set is upper
semianalytic. -/
lemma AnalyticSet.upperSemiAnalytic_measure_prodMk_left_sfinite {A : Set (X × Y)}
    (hA : AnalyticSet A) (ν : Measure Y) [SFinite ν] :
    UpperSemiAnalytic fun x ↦ ν (Prod.mk x ⁻¹' A) := by
  convert (hA.upperSemiAnalytic_indicator_const 1).lintegral_prod_right ν using 2 with x
  rw [← lintegral_indicator_one₀ ((hA.preimage (Continuous.prodMk_right x)).nullMeasurableSet ν)]
  rfl

end MeasureTheory
