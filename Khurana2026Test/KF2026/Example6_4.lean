/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Khurana2026Test.KF2026.BoundedMean
public import Khurana2026Test.KF2026.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import Khurana2026Test.KF2026.PropositionE_1
import Khurana2026Test.KF2026.PropositionE_2
import LMLExplore.MeasureTheory.Measure.ProbabilityMeasure.Separable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.LowerSemicontinuous

/-!
# Example 6.4: a conditional Wasserstein ball

On a compact metric space, the local set of the conditional Wasserstein model is the ball of radius
`ρ` around a nominal law `P₀` for the `1`-Wasserstein distance, Tau Ceti's
`TauCeti.wassersteinEDist 1` [KF26, Example 6.4]. On an uncountable space with `ρ > 0`, the ball is
nonempty and compact, the graph of the constant correspondence is Borel, the ball is not locally
dominated, and for every `1`-Lipschitz `f` and `λ ∈ [0, 1 / (D + ρ)]`, with `D` the diameter, the
factor `1 + λ (f(y) - E_{P₀}[f] - ρ)` is nonnegative with mean at most `1` under every law of the
ball (`example_6_4`). On `[0, 1]`, a ball of small radius around a law with density bounded below
on an interval is not a finite-feature null (`example_6_4_interval`, [KF26, Appendix E.3]), while
a ball around a point mass is one, by [KF26, (9)] (`example_6_4_dirac`). The paper takes
`ρ < D`, which the claims do not use, and notes that the ball is convex.

For the interval, the boundary law `Q⋆` is that of the paper, `transportedLaw`: a part of the mass
of `P₀` on `[a, a + d]` is translated by `d`. Its distance to `P₀` is bounded by the
Kantorovich–Rubinstein duality, instead of the formula with the distribution functions. The
infinitely many witnesses are the truncations `y ↦ min y m`, for `m` between `a + 2 d` and `b`,
instead of the perturbations by tent functions of the paper.

## Main statements

* `isClosed_wassersteinBall`, `not_isLocallyDominated_wassersteinBall`: a ball is weakly closed, and
  a ball of positive radius in an uncountable compact space is not locally dominated.
* `krFactor_nonneg`, `integral_krFactor_le_one`: the Kantorovich–Rubinstein betting factors.
* `transportedLaw_mem_wassersteinBall`, `integral_truncCoord_transportedLaw_sub`: the boundary law
  and its witnesses [KF26, Appendix E.3].
* `example_6_4`, `example_6_4_interval`, `example_6_4_dirac`: the claims of [KF26, Example 6.4].

## References

* [KF26] D. Khurana and R. Frongillo, *Test supermartingales are complete for locally defined
  sequential hypotheses*, version of August 30, 2026.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal unitInterval

namespace Khurana2026Test

/-- The ball of radius `ρ` around `P₀` for the `1`-Wasserstein distance [KF26, Example 6.4]. -/
noncomputable def wassersteinBall {Y : Type*} [MeasurableSpace Y] [EDist Y] (P₀ : Measure Y)
    (ρ : ℝ) : Set (ProbabilityMeasure Y) :=
  {Q | TauCeti.wassersteinEDist 1 Q.toMeasure P₀ ≤ ENNReal.ofReal ρ}

/-! ### Regularity, nondomination and betting factors -/

section Compact

variable {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {P₀ : ProbabilityMeasure Y} {ρ : ℝ} {f : Y → ℝ} {l : ℝ}

/-- A continuous real function on a compact space is integrable for every law. -/
lemma integrable_of_continuous_of_compactSpace (hf : Continuous f) (μ : Measure Y)
    [IsFiniteMeasure μ] : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A Wasserstein ball is closed for the topology of weak convergence [KF26, Appendix E.3]. -/
lemma isClosed_wassersteinBall (P₀ : ProbabilityMeasure Y) (ρ : ℝ) :
    IsClosed (wassersteinBall P₀.toMeasure ρ) :=
  (LowerSemicontinuous.comp (TauCeti.lowerSemicontinuous_wassersteinEDist (X := Y) 1)
    (continuous_id.prodMk continuous_const)).isClosed_preimage (ENNReal.ofReal ρ)

/-- The center of a Wasserstein ball is in the ball. -/
lemma self_mem_wassersteinBall (P₀ : ProbabilityMeasure Y) (ρ : ℝ) :
    P₀ ∈ wassersteinBall P₀.toMeasure ρ := by
  simp [wassersteinBall]

/-- **The easy half of the Kantorovich–Rubinstein duality** on a Wasserstein ball
[KF26, Example 6.4]: a `1`-Lipschitz function gains at most `ρ` in mean. -/
lemma integral_sub_integral_le_of_mem_wassersteinBall (hρ : 0 ≤ ρ) (hf : LipschitzWith 1 f)
    {Q : ProbabilityMeasure Y} (hQ : Q ∈ wassersteinBall P₀.toMeasure ρ) :
    ∫ y, f y ∂Q.toMeasure - ∫ y, f y ∂P₀.toMeasure ≤ ρ :=
  (ENNReal.ofReal_le_ofReal_iff hρ).1
    ((TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hf
      (integrable_of_continuous_of_compactSpace hf.continuous _)
      (integrable_of_continuous_of_compactSpace hf.continuous _)).trans hQ)

/-- The **Kantorovich–Rubinstein betting factor** `1 + l (f - E_{P₀}[f] - ρ)`
[KF26, Example 6.4]. -/
noncomputable def krFactor (P₀ : Measure Y) (ρ l : ℝ) (f : Y → ℝ) (y : Y) : ℝ :=
  1 + l * (f y - ∫ x, f x ∂P₀ - ρ)

omit [CompactSpace Y] [BorelSpace Y] in
lemma continuous_krFactor (P₀ : Measure Y) (ρ l : ℝ) (hf : Continuous f) :
    Continuous (krFactor P₀ ρ l f) := by
  unfold krFactor
  fun_prop

/-- The mean of a betting factor. -/
lemma integral_krFactor (P₀ : Measure Y) (ρ l : ℝ) (hf : Continuous f) (Q : Measure Y)
    [IsProbabilityMeasure Q] :
    ∫ y, krFactor P₀ ρ l f y ∂Q = 1 + l * (∫ y, f y ∂Q - ∫ y, f y ∂P₀ - ρ) := by
  have hi := integrable_of_continuous_of_compactSpace hf Q
  have hi' : Integrable (fun y ↦ f y - ∫ x, f x ∂P₀) Q := hi.sub (integrable_const _)
  have hi'' : Integrable (fun y ↦ f y - ∫ x, f x ∂P₀ - ρ) Q := hi'.sub (integrable_const _)
  unfold krFactor
  rw [integral_add (integrable_const _) (hi''.const_mul _), integral_const_mul,
    integral_sub hi' (integrable_const _), integral_sub hi (integrable_const _)]
  simp

/-- The betting factors of a stake at most `1 / (D + ρ)` are nonnegative. -/
lemma krFactor_nonneg (hρ : 0 < ρ) (hf : LipschitzWith 1 f)
    (hl : l ∈ Icc 0 (Metric.diam (univ : Set Y) + ρ)⁻¹) (y : Y) :
    0 ≤ krFactor P₀.toMeasure ρ l f y := by
  have hD : 0 < Metric.diam (univ : Set Y) + ρ := add_pos_of_nonneg_of_pos Metric.diam_nonneg hρ
  have hle (x : Y) : f x ≤ f y + Metric.diam (univ : Set Y) := by
    have h1 : f x - f y ≤ dist x y :=
      (le_abs_self _).trans (by simpa [Real.dist_eq] using hf.dist_le_mul x y)
    have h2 := Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ y)
    linarith
  have hint : ∫ x, f x ∂P₀.toMeasure ≤ f y + Metric.diam (univ : Set Y) := by
    simpa using integral_mono (integrable_of_continuous_of_compactSpace hf.continuous P₀.toMeasure)
      (integrable_const _) hle
  have h1 : l * (Metric.diam (univ : Set Y) + ρ) ≤ 1 := by
    simpa [hD.ne'] using mul_le_mul_of_nonneg_right hl.2 hD.le
  have h2 := mul_le_mul_of_nonneg_left
    (show -(Metric.diam (univ : Set Y) + ρ) ≤ f y - ∫ x, f x ∂P₀.toMeasure - ρ by linarith) hl.1
  unfold krFactor
  linarith

/-- The betting factors have mean at most `1` under the laws of the ball. -/
lemma integral_krFactor_le_one (hρ : 0 ≤ ρ) (hf : LipschitzWith 1 f) (hl : 0 ≤ l)
    {Q : ProbabilityMeasure Y} (hQ : Q ∈ wassersteinBall P₀.toMeasure ρ) :
    ∫ y, krFactor P₀.toMeasure ρ l f y ∂Q.toMeasure ≤ 1 := by
  rw [integral_krFactor _ _ _ hf.continuous]
  have h := integral_sub_integral_le_of_mem_wassersteinBall hρ hf hQ
  linarith [mul_nonpos_of_nonneg_of_nonpos hl (sub_nonpos.2 h)]

/-- **A Wasserstein ball of positive radius is not locally dominated** on an uncountable space
[KF26, Appendix E.3]: it contains the laws `(1 - ε) P₀ + ε δ_x`, for some `ε > 0`. -/
lemma not_isLocallyDominated_wassersteinBall [Uncountable Y] (P₀ : ProbabilityMeasure Y)
    (hρ : 0 < ρ) : ¬ IsLocallyDominated (wassersteinBall P₀.toMeasure ρ) := by
  set D := Metric.diam (univ : Set Y) with hD_def
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  set ε := ρ / (D + ρ)
  have hε0 : 0 < ε := by positivity
  have hε1 : 0 ≤ 1 - ε := sub_nonneg.2 ((div_le_one (by positivity)).2 (by linarith))
  have hsum : ENNReal.ofReal (1 - ε) + ENNReal.ofReal ε = 1 :=
    ofReal_add_ofReal_eq_one hε1 hε0.le (by ring)
  have hdist (x y : Y) : edist y x ≤ ENNReal.ofReal D := by
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal
      (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ y) (mem_univ x))
  refine not_isLocallyDominated_of_uncountable
    (Q := fun x : Y ↦ ProbabilityMeasure.convexComb hsum P₀ (diracProba x)) (fun x ↦ ?_)
    (B := fun x ↦ {x}) (fun x ↦ measurableSet_singleton _)
    (fun x y hxy ↦ by simpa [Function.onFun] using hxy) fun x ↦ ?_
  · -- keep the common part `(1 - ε) P₀`, and move the rest to `x`
    have hP₀ : P₀.toMeasure =
        ENNReal.ofReal (1 - ε) • P₀.toMeasure + ENNReal.ofReal ε • P₀.toMeasure := by
      rw [← add_smul, hsum, one_smul]
    have hle := TauCeti.wassersteinEDist_add_smul_dirac_le (X := Y) measurable_edist 1
      (ENNReal.ofReal (1 - ε) • P₀.toMeasure) (ENNReal.ofReal ε • P₀.toMeasure) x
    rw [← hP₀, smul_apply, measure_univ, smul_eq_mul, mul_one,
      TauCeti.wassersteinEDist_comm measurable_edist] at hle
    refine (show TauCeti.wassersteinEDist 1 _ P₀.toMeasure ≤ _ by
      simpa [ProbabilityMeasure.toMeasure_convexComb, toMeasure_diracProba] using hle).trans ?_
    calc eLpNorm (fun y ↦ edist y x) 1 (ENNReal.ofReal ε • P₀.toMeasure)
        = ∫⁻ y, edist y x ∂(ENNReal.ofReal ε • P₀.toMeasure) := by
          rw [eLpNorm_one_eq_lintegral_eNorm (by fun_prop)]
          simp
      _ ≤ ∫⁻ _, ENNReal.ofReal D ∂(ENNReal.ofReal ε • P₀.toMeasure) := lintegral_mono (hdist x)
      _ = ENNReal.ofReal (D * ε) := by simp [ENNReal.ofReal_mul hD0]
      _ ≤ ENNReal.ofReal ρ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  · simp [ProbabilityMeasure.toMeasure_convexComb, toMeasure_diracProba, hε0]

end Compact

/-- **A conditional Wasserstein ball** [KF26, Example 6.4]: regularity, nondomination and the
Kantorovich–Rubinstein betting factors. -/
theorem example_6_4 {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [Uncountable Y] (P₀ : ProbabilityMeasure Y) {ρ : ℝ} (hρ : 0 < ρ) :
    (wassersteinBall P₀.toMeasure ρ).Nonempty ∧ IsCompact (wassersteinBall P₀.toMeasure ρ) ∧
      (∀ t, MeasurableSet (localGraph (fun _ _ ↦ wassersteinBall P₀.toMeasure ρ) t)) ∧
      ¬ IsLocallyDominated (wassersteinBall P₀.toMeasure ρ) ∧
      ∀ f : Y → ℝ, LipschitzWith 1 f → ∀ l ∈ Icc 0 (Metric.diam (univ : Set Y) + ρ)⁻¹,
        (∀ y, 0 ≤ 1 + l * (f y - ∫ x, f x ∂P₀.toMeasure - ρ)) ∧
        ∀ Q ∈ wassersteinBall P₀.toMeasure ρ,
          ∫ y, (1 + l * (f y - ∫ x, f x ∂P₀.toMeasure - ρ)) ∂Q.toMeasure ≤ 1 :=
  ⟨⟨P₀, self_mem_wassersteinBall P₀ ρ⟩, (isClosed_wassersteinBall P₀ ρ).isCompact,
    fun _ ↦ measurable_snd (isClosed_wassersteinBall P₀ ρ).measurableSet,
    not_isLocallyDominated_wassersteinBall P₀ hρ,
    fun _ hf _ hl ↦ ⟨krFactor_nonneg hρ hf hl, fun _ ↦ integral_krFactor_le_one hρ.le hf hl.1⟩⟩

/-! ### The interval around a diffuse law -/

section Interval

variable {P₀ : ProbabilityMeasure I} {a b c d α r ρ : ℝ}

/-- The measure on `[0, 1]` of density `α` on the translate by `r` of the interval `[a, a + d]`,
with the points outside of `[0, 1]` moved to the closest end. -/
noncomputable def lebBlock (α a d r : ℝ) : Measure I :=
  ENNReal.ofReal α •
    (volume.restrict (Icc a (a + d))).map fun x ↦ projIcc (0 : ℝ) 1 zero_le_one (x + r)

lemma continuous_projIcc_add (r : ℝ) :
    Continuous fun x : ℝ ↦ projIcc (0 : ℝ) 1 zero_le_one (x + r) :=
  continuous_projIcc.comp (by fun_prop)

instance : IsFiniteMeasure (lebBlock α a d r) := by
  unfold lebBlock
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

/-- The mass of a block does not depend on the translation. -/
lemma lebBlock_univ : lebBlock α a d r univ = ENNReal.ofReal α * ENNReal.ofReal d := by
  simp [lebBlock, Measure.map_apply (continuous_projIcc_add r).measurable MeasurableSet.univ]

/-- The integral against a block. -/
lemma integral_lebBlock (hα : 0 ≤ α) {f : I → ℝ} (hf : Continuous f) :
    ∫ y, f y ∂lebBlock α a d r =
      α * ∫ x in Icc a (a + d), f (projIcc 0 1 zero_le_one (x + r)) := by
  rw [lebBlock, integral_smul_measure, ENNReal.toReal_ofReal hα, smul_eq_mul,
    integral_map (continuous_projIcc_add r).aemeasurable hf.aestronglyMeasurable]

/-- A law that is at least `c` times the Lebesgue measure on `[a, b]` is above the blocks of density
`c` on the subintervals of `[a, b]`. -/
lemma lebBlock_le (hP₀ : ∀ A : Set ℝ, MeasurableSet A → A ⊆ Icc a b →
      ENNReal.ofReal c * volume A ≤ P₀.toMeasure.map ((↑) : I → ℝ) A) (hd : a + d ≤ b) :
    lebBlock c a d 0 ≤ P₀.toMeasure := by
  refine Measure.le_iff.2 fun A hA ↦ ?_
  have hm := (continuous_projIcc_add 0).measurable hA
  have hm' : MeasurableSet ((fun x : ℝ ↦ projIcc (0 : ℝ) 1 zero_le_one (x + 0)) ⁻¹' A ∩
    Icc a (a + d)) := hm.inter measurableSet_Icc
  rw [lebBlock, smul_apply, smul_eq_mul,
    Measure.map_apply (continuous_projIcc_add 0).measurable hA, Measure.restrict_apply hm]
  refine (hP₀ _ hm' (inter_subset_right.trans (Icc_subset_Icc_right hd))).trans ?_
  rw [Measure.map_apply measurable_subtypeVal hm']
  refine measure_mono fun y hy ↦ ?_
  simpa using hy.1

/-- An interval on which a law on `[0, 1]` is at least a positive multiple of the Lebesgue measure
is contained in `[0, 1]`. -/
lemma nonneg_and_le_one_of_le_map (hab : a < b) (hc : 0 < c)
    (hP₀ : ∀ A : Set ℝ, MeasurableSet A → A ⊆ Icc a b →
      ENNReal.ofReal c * volume A ≤ P₀.toMeasure.map ((↑) : I → ℝ) A) : 0 ≤ a ∧ b ≤ 1 := by
  -- the subintervals of `[a, b]` out of `[0, 1]` have measure `0`
  have key {u v : ℝ} (huv : u < v) (hsub : Ioo u v ⊆ Icc a b) : ¬ Disjoint (Ioo u v) I := by
    intro hdisj
    have h := hP₀ _ measurableSet_Ioo hsub
    have h0 : ((↑) : I → ℝ) ⁻¹' Ioo u v = ∅ :=
      eq_empty_of_forall_notMem fun y hy ↦ disjoint_left.1 hdisj hy y.prop
    rw [Measure.map_apply measurable_subtypeVal measurableSet_Ioo, h0, measure_empty,
      Real.volume_Ioo, nonpos_iff_eq_zero, mul_eq_zero] at h
    simp only [ENNReal.ofReal_eq_zero] at h
    rcases h with h | h <;> linarith
  constructor
  · by_contra! ha
    refine key (u := a) (v := min 0 b) (lt_min ha hab)
      (fun x hx ↦ ⟨hx.1.le, hx.2.le.trans (min_le_right _ _)⟩) ?_
    exact disjoint_left.2 fun x hx hx' ↦ (hx.2.trans_le (min_le_left _ _)).not_ge hx'.1
  · by_contra! hb
    refine key (u := max a 1) (v := b) (max_lt hab hb)
      (fun x hx ↦ ⟨(le_max_left _ _).trans hx.1.le, hx.2.le⟩) ?_
    exact disjoint_left.2 fun x hx hx' ↦ ((le_max_right _ _).trans_lt hx.1).not_ge hx'.2

/-- The **transported law** `Q⋆` of [KF26, Appendix E.3]: the mass of density `α` that `P₀` puts on
`[a, a + d]` is translated by `d`. -/
noncomputable def transportedLaw (P₀ : ProbabilityMeasure I) (α a d : ℝ)
    (h : lebBlock α a d 0 ≤ P₀.toMeasure) : ProbabilityMeasure I :=
  ⟨P₀.toMeasure - lebBlock α a d 0 + lebBlock α a d d, ⟨by
    rw [add_apply, lebBlock_univ, ← lebBlock_univ (r := 0), ← add_apply,
      Measure.sub_add_cancel_of_le h, measure_univ]⟩⟩

variable (h : lebBlock α a d 0 ≤ P₀.toMeasure)

lemma toMeasure_transportedLaw : (transportedLaw P₀ α a d h).toMeasure =
    P₀.toMeasure - lebBlock α a d 0 + lebBlock α a d d := rfl

/-- The gain in mean from `P₀` to the transported law. -/
lemma integral_transportedLaw_sub (hα : 0 ≤ α) {f : I → ℝ} (hf : Continuous f) :
    ∫ y, f y ∂(transportedLaw P₀ α a d h).toMeasure - ∫ y, f y ∂P₀.toMeasure =
      α * ∫ x in Icc a (a + d), (f (projIcc 0 1 zero_le_one (x + d)) -
        f (projIcc 0 1 zero_le_one (x + 0))) := by
  have hi (μ : Measure I) [IsFiniteMeasure μ] : Integrable f μ :=
    integrable_of_continuous_of_compactSpace hf μ
  have hi' (r : ℝ) : IntegrableOn (fun x ↦ f (projIcc 0 1 zero_le_one (x + r))) (Icc a (a + d)) :=
    (hf.comp (continuous_projIcc_add r)).integrableOn_Icc
  have hP₀ : ∫ y, f y ∂P₀.toMeasure = ∫ y, f y ∂(P₀.toMeasure - lebBlock α a d 0) +
      ∫ y, f y ∂lebBlock α a d 0 := by
    rw [← integral_add_measure (hi _) (hi _), Measure.sub_add_cancel_of_le h]
  rw [toMeasure_transportedLaw, integral_add_measure (hi _) (hi _), hP₀,
    integral_lebBlock hα hf, integral_lebBlock hα hf, integral_sub (hi' d) (hi' 0)]
  ring

/-- The transported law is at distance at most `α d²` from `P₀` [KF26, Appendix E.3]. -/
lemma transportedLaw_mem_wassersteinBall (hα : 0 ≤ α) (hd : 0 ≤ d) :
    transportedLaw P₀ α a d h ∈ wassersteinBall P₀.toMeasure (α * d ^ 2) := by
  change TauCeti.wassersteinEDist 1 _ _ ≤ _
  rw [TauCeti.wassersteinEDist_one_eq_iSup_of_compactSpace]
  refine iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal ?_
  rw [integral_transportedLaw_sub h hα hf.continuous]
  refine mul_le_mul_of_nonneg_left ?_ hα
  have hlip : LipschitzWith 1 fun x ↦ f (projIcc 0 1 zero_le_one x) :=
    (hf.comp (LipschitzWith.projIcc (zero_le_one (α := ℝ)))).weaken (mul_one 1).le
  have hle (x : ℝ) : f (projIcc 0 1 zero_le_one (x + d)) - f (projIcc 0 1 zero_le_one (x + 0)) ≤
      d := by
    have := (le_abs_self _).trans
      ((Real.dist_eq _ _).symm.trans_le (hlip.dist_le_mul (x + d) (x + 0)))
    simpa [abs_of_nonneg hd] using this
  calc ∫ x in Icc a (a + d), (f (projIcc 0 1 zero_le_one (x + d)) -
        f (projIcc 0 1 zero_le_one (x + 0)))
      ≤ ∫ _ in Icc a (a + d), d :=
        integral_mono (((hf.continuous.comp (continuous_projIcc_add d)).sub
          (hf.continuous.comp (continuous_projIcc_add 0))).integrableOn_Icc)
          (integrable_const _) hle
    _ = d ^ 2 := by simp [hd, sq]

/-- The **truncated coordinate** `y ↦ min y m` of `[0, 1]`: these Kantorovich–Rubinstein witnesses
replace the tent perturbations of [KF26, Appendix E.3]. -/
noncomputable def truncCoord (m : ℝ) (y : I) : ℝ :=
  min (y : ℝ) m

lemma lipschitzWith_truncCoord (m : ℝ) : LipschitzWith 1 (truncCoord m) := by
  unfold truncCoord
  exact LipschitzWith.subtypeVal _ |>.min_const m

/-- The truncated coordinates are saturated: their gain in mean from `P₀` to the transported law is
`α d²` when the truncation is above the transported mass. -/
lemma integral_truncCoord_transportedLaw_sub (hα : 0 ≤ α) (hd : 0 ≤ d) (ha : 0 ≤ a) {m : ℝ}
    (hm : a + 2 * d ≤ m) (h1 : a + 2 * d ≤ 1) :
    ∫ y, truncCoord m y ∂(transportedLaw P₀ α a d h).toMeasure -
      ∫ y, truncCoord m y ∂P₀.toMeasure = α * d ^ 2 := by
  rw [integral_transportedLaw_sub h hα (lipschitzWith_truncCoord m).continuous]
  congr 1
  calc ∫ x in Icc a (a + d), (truncCoord m (projIcc 0 1 zero_le_one (x + d)) -
        truncCoord m (projIcc 0 1 zero_le_one (x + 0)))
      = ∫ _ in Icc a (a + d), d := by
        refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
        have h2 : x + d ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        have h3 : x + 0 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
        simp only [truncCoord, projIcc_of_mem _ h2, projIcc_of_mem _ h3]
        rw [min_eq_left (by linarith [hx.2]), min_eq_left (by linarith [hx.2])]
        ring
    _ = d ^ 2 := by simp [hd, sq]

/-- A property that holds almost surely for the transported law holds almost everywhere on
`[a, b]`. -/
lemma ae_restrict_of_ae_transportedLaw (hP₀ : ∀ A : Set ℝ, MeasurableSet A → A ⊆ Icc a b →
      ENNReal.ofReal c * volume A ≤ P₀.toMeasure.map ((↑) : I → ℝ) A) (hα : 0 ≤ α) (hαc : α < c)
    (hd : a + d ≤ b) {p : I → Prop} (hp : ∀ᵐ y ∂(transportedLaw P₀ α a d h).toMeasure, p y) :
    ∀ᵐ x ∂volume.restrict (Ioo a b), p (projIcc 0 1 zero_le_one x) := by
  -- the law is at least `c - α` times the Lebesgue measure on `[a, b]`
  have hle : lebBlock (c - α) a (b - a) 0 ≤ (transportedLaw P₀ α a d h).toMeasure := by
    refine le_trans (Measure.le_iff.2 fun A hA ↦ ?_) (Measure.le_add_right le_rfl)
    rw [Measure.sub_apply hA h]
    refine ENNReal.le_sub_of_add_le_right (measure_ne_top _ _) ?_
    refine le_trans ?_ (lebBlock_le (d := b - a) hP₀ (by linarith) A)
    have hmono : lebBlock α a d 0 A ≤ lebBlock α a (b - a) 0 A := by
      simp only [lebBlock, smul_apply, smul_eq_mul,
        Measure.map_apply (continuous_projIcc_add 0).measurable hA]
      gcongr
      linarith
    refine (add_le_add le_rfl hmono).trans_eq ?_
    simp only [lebBlock, smul_apply, smul_eq_mul]
    rw [← add_mul, ← ENNReal.ofReal_add (by linarith) hα, sub_add_cancel]
  have hp' : ∀ᵐ y ∂lebBlock (c - α) a (b - a) 0, p y := ae_mono hle hp
  rw [lebBlock, Measure.ae_ennreal_smul_measure_iff (by simpa using hαc)] at hp'
  have h' := ae_of_ae_map (continuous_projIcc_add 0).aemeasurable hp'
  simp only [add_zero, add_sub_cancel] at h'
  exact ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl) h'

/-- The betting factors of the truncated coordinates are linearly independent modulo equality almost
everywhere on an interval that contains the truncation levels: the second difference at the level
`m` of the factor of `m` is the only one that does not vanish. -/
lemma eq_zero_of_sum_krFactor_truncCoord_ae_eq_zero (μ : Measure I) {l : ℝ} (hl : 0 < l)
    (ha : 0 ≤ a) (hb : b ≤ 1) {J : Set ℝ} (hJ : J ⊆ Ioo a b) (s : Finset J) (w : J → ℝ)
    (hs : ∀ᵐ x ∂volume.restrict (Ioo a b),
      ∑ m ∈ s, w m * krFactor μ ρ l (truncCoord m) (projIcc 0 1 zero_le_one x) = 0) :
    ∀ m ∈ s, w m = 0 := by
  intro m hm
  have hcont : Continuous fun x ↦
      ∑ m ∈ s, w m * krFactor μ ρ l (truncCoord m) (projIcc 0 1 zero_le_one x) :=
    continuous_finsetSum _ fun m _ ↦ continuous_const.mul
      ((continuous_krFactor μ ρ l (lipschitzWith_truncCoord m).continuous).comp continuous_projIcc)
  have hall {x : ℝ} (hx : x ∈ Ioo a b) :
      ∑ m ∈ s, w m * krFactor μ ρ l (truncCoord m) (projIcc 0 1 zero_le_one x) = 0 :=
    Measure.eqOn_open_of_ae_eq (μ := volume) hs isOpen_Ioo hcont.continuousOn continuousOn_const hx
  -- a step `δ` that stays in the interval and does not reach the other levels
  obtain ⟨δ, hδ0, hδa, hδb, hδs⟩ : ∃ δ > 0, a < m - δ ∧ (m : ℝ) + δ < b ∧
      ∀ i ∈ s, i ≠ m → δ ≤ |(i : ℝ) - m| := by
    have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < m - a :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (sub_pos.2 (hJ m.prop).1))
    have h2 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < b - m :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (sub_pos.2 (hJ m.prop).2))
    have h3 : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i ∈ s, i ≠ m → δ ≤ |(i : ℝ) - m| := by
      refine (eventually_all_finset s).2 fun i _ ↦ ?_
      by_cases him : i = m
      · exact .of_forall fun _ h ↦ absurd him h
      · have : 0 < |(i : ℝ) - m| := abs_pos.2 (sub_ne_zero.2 fun h ↦ him (Subtype.ext h))
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds this)]
          with δ hδ _ using hδ.le
    obtain ⟨δ, h1, h2, h3, h0⟩ := (h1.and (h2.and (h3.and self_mem_nhdsWithin))).exists
    exact ⟨δ, h0, by linarith, by linarith, h3⟩
  have hp {x : ℝ} (hx : x ∈ Ioo a b) : (projIcc (0 : ℝ) 1 zero_le_one x : ℝ) = x := by
    rw [projIcc_of_mem _ ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩]
  have hx1 : (m : ℝ) + δ ∈ Ioo a b := ⟨by linarith, hδb⟩
  have hx2 : (m : ℝ) - δ ∈ Ioo a b := ⟨hδa, by linarith⟩
  have hdiff (i) (hi : i ∈ s) :
      w i * krFactor μ ρ l (truncCoord i) (projIcc 0 1 zero_le_one (m + δ)) +
        w i * krFactor μ ρ l (truncCoord i) (projIcc 0 1 zero_le_one (m - δ)) -
        2 * (w i * krFactor μ ρ l (truncCoord i) (projIcc 0 1 zero_le_one m)) =
      if i = m then -(w m * l * δ) else 0 := by
    simp only [krFactor, truncCoord, hp hx1, hp hx2, hp (hJ m.prop)]
    split_ifs with him
    · subst him
      rw [min_eq_right (by linarith), min_eq_left (by linarith), min_self]
      ring
    · rcases le_abs.1 (hδs i hi him) with h | h
      · rw [min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left (by linarith)]
        ring
      · rw [min_eq_right (by linarith), min_eq_right (by linarith), min_eq_right (by linarith)]
        ring
  have hsum := Finset.sum_congr rfl hdiff
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hall hx1, hall hx2,
    hall (hJ m.prop), Finset.sum_ite_eq' s m, ite_eq_left hm] at hsum
  have h0 : w m * (l * δ) = 0 := by linarith
  exact (mul_eq_zero.1 h0).resolve_right (by positivity)

end Interval

/-- **A small Wasserstein ball around a diffuse law is not a finite-feature null**
[KF26, Example 6.4], proved in [KF26, Appendix E.3]: on `[0, 1]`, if `P₀ ≥ c · Leb` on `[a, b]`
and `0 < ρ < c (b - a)² / 16`, the ball of radius `ρ` around `P₀` is not a finite-feature null. -/
theorem example_6_4_interval (P₀ : ProbabilityMeasure unitInterval) {a b c ρ : ℝ} (hab : a < b)
    (hP₀ : ∀ A : Set ℝ, MeasurableSet A → A ⊆ Icc a b →
      ENNReal.ofReal c * volume A ≤ P₀.toMeasure.map ((↑) : unitInterval → ℝ) A)
    (hρ : 0 < ρ) (hρc : ρ < c * (b - a) ^ 2 / 16) :
    ¬ IsFiniteFeatureNull (wassersteinBall P₀.toMeasure ρ) := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hc : 0 < c := by
    by_contra! hc
    linarith [mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg (b - a))]
  obtain ⟨ha, hb⟩ := nonneg_and_le_one_of_le_map hab hc hP₀
  -- the mass of density `α` on `[a, a + d]` is moved to `[a + d, a + 2 d]`
  set d := (b - a) / 4 with hd_def
  have hd : 0 < d := by positivity
  set α := ρ / d ^ 2 with hα_def
  have hα : 0 < α := by positivity
  have hαρ : α * d ^ 2 = ρ := by rw [hα_def]; field_simp
  have hαc : α < c := by
    rw [hα_def, div_lt_iff₀ (by positivity), hd_def]
    linarith [div_pow (b - a) 4 2]
  have hle : lebBlock α a d 0 ≤ P₀.toMeasure := by
    refine lebBlock_le (b := b) (fun A hA hAb ↦ le_trans ?_ (hP₀ A hA hAb)) (by linarith)
    gcongr
  have hQ := transportedLaw_mem_wassersteinBall hle hα.le hd.le
  rw [hαρ] at hQ
  set l := (Metric.diam (univ : Set I) + ρ)⁻¹ with hl_def
  have hl : 0 < l := inv_pos.2 (add_pos_of_nonneg_of_pos Metric.diam_nonneg hρ)
  have hJ : Ioo (a + 2 * d) b ⊆ Ioo a b := Ioo_subset_Ioo_left (by linarith)
  have : Infinite (Ioo (a + 2 * d) b) := (Ioo_infinite (by linarith)).to_subtype
  have hlip := lipschitzWith_truncCoord
  have h0 (m : ℝ) := krFactor_nonneg (P₀ := P₀) hρ (hlip m) ⟨hl.le, le_rfl⟩
  have hlint (m : ℝ) (Q : ProbabilityMeasure I) :
      ∫⁻ y, ENNReal.ofReal (krFactor P₀.toMeasure ρ l (truncCoord m) y) ∂Q.toMeasure =
        ENNReal.ofReal (∫ y, krFactor P₀.toMeasure ρ l (truncCoord m) y ∂Q.toMeasure) :=
    (ofReal_integral_eq_lintegral_ofReal (integrable_of_continuous_of_compactSpace
      (continuous_krFactor _ _ _ (hlip m).continuous) _) (.of_forall (h0 m))).symm
  refine not_isFiniteFeatureNull_of_forall_sum_ae_eq_zero hQ
    (E := fun m : Ioo (a + 2 * d) b ↦ krFactor P₀.toMeasure ρ l (truncCoord m))
    (fun m ↦ (continuous_krFactor _ _ _ (hlip m).continuous).measurable) (fun m ↦ h0 m)
    (fun m Q hQ ↦ ?_) (fun m ↦ ?_) fun s w hs ↦ ?_
  · rw [hlint, ENNReal.ofReal_le_one]
    exact integral_krFactor_le_one hρ.le (hlip m) hl.le hQ
  · rw [hlint, integral_krFactor _ _ _ (hlip m).continuous,
      integral_truncCoord_transportedLaw_sub hle hα.le hd.le ha m.prop.1.le (by linarith), hαρ]
    simp
  · exact eq_zero_of_sum_krFactor_truncCoord_ae_eq_zero P₀.toMeasure hl ha hb hJ s w
      (ae_restrict_of_ae_transportedLaw hle hP₀ hα.le hαc (by linarith) hs)

/-- **A Wasserstein ball around a point mass is a single expectation constraint**
[KF26, Example 6.4, (9)]: on a compact metric space, `W₁(Q, δ_{y₀}) = E_Q[d(Y, y₀)]`, so the ball is
a finite-feature null. -/
theorem example_6_4_dirac {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (y₀ : Y) (ρ : ℝ) :
    IsFiniteFeatureNull (wassersteinBall (Measure.dirac y₀) ρ) := by
  refine ⟨1, fun y _ ↦ dist y y₀, {v | v 0 ≤ max ρ 0}, by fun_prop, ⟨0, by simp⟩,
    (convex_Iic (max ρ 0)).affine_preimage (LinearMap.proj 0 : (Fin 1 → ℝ) →ₗ[ℝ] ℝ).toAffineMap,
    fun Q ↦ ?_⟩
  have hint : Integrable (fun y ↦ dist y y₀) Q.toMeasure :=
    integrable_of_continuous_of_compactSpace (by fun_prop) _
  have hi (i : Fin 1) : Integrable (fun y ↦ (fun _ : Fin 1 ↦ dist y y₀) i) Q.toMeasure := hint
  have hW : TauCeti.wassersteinEDist 1 Q.toMeasure (Measure.dirac y₀) =
      ENNReal.ofReal (∫ y, dist y y₀ ∂Q.toMeasure) := by
    rw [TauCeti.wassersteinEDist_dirac_right measurable_edist,
      eLpNorm_one_eq_lintegral_eNorm (by fun_prop),
      ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ dist_nonneg)]
    simp [edist_dist]
  have hmean : (∫ y, (fun _ : Fin 1 ↦ dist y y₀) ∂Q.toMeasure) 0 = ∫ y, dist y y₀ ∂Q.toMeasure :=
    eval_integral hi 0
  simp only [wassersteinBall, mem_ofPred_eq, hW, integrable_pi_iff.2 hi, true_and, hmean]
  rw [← ENNReal.ofReal_le_ofReal_iff (le_max_right ρ 0)]
  simp [ENNReal.ofReal_max]

end Khurana2026Test
