/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import LMLExplore.MeasureTheory.Measure.ProbabilityMeasure.Separable
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# The space of laws on a Polish space

The probability measures on a Polish space `X`, with the topology of weak convergence, form a
Polish space. The complete metric is the Lévy–Prokhorov distance for a complete metric of `X`: a
Cauchy sequence of laws is tight, so that Prokhorov's theorem gives it a convergent subsequence.

For the tightness, take radii `δ m` with a small sum. The first terms of the sequence are
concentrated on a compact set `K m` up to a mass `δ m`, and the other terms are at distance less
than `δ m` from one of them. All the terms are then concentrated on the closed `δ m`-thickening of
`K m` up to a mass `2 * δ m`, and the intersection of these thickenings is compact.

## Main statements

* `MeasureTheory.LevyProkhorov.isTightMeasureSet_range_of_cauchySeq`: a Cauchy sequence for the
  Lévy–Prokhorov distance on a complete separable metric space is tight.
* `MeasureTheory.LevyProkhorov.instCompleteSpaceProbabilityMeasure`: the Lévy–Prokhorov distance on
  the laws on a complete separable metric space is complete.
* `MeasureTheory.instPolishSpaceProbabilityMeasure`: the laws on a Polish space form a Polish space
  [Kec95, Theorem 17.23].
* `MeasureTheory.instStandardBorelSpaceProbabilityMeasure`: the laws on a standard Borel space, with
  the Giry σ-algebra, form a standard Borel space.

## References

* [Kec95] A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995.
* [Par67] K. R. Parthasarathy, *Probability Measures on Metric Spaces*, Academic Press, 1967.
-/

@[expose] public section

open Filter Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X]

section Metric

variable [PseudoMetricSpace X] [OpensMeasurableSpace X]

/-- If `μ` charges `K` with mass at least `1 - δ` and `ν` is at Lévy–Prokhorov distance less than
`δ` from `μ`, then `ν` charges the closed `δ`-thickening of `K` with mass at least `1 - 2 δ`. -/
lemma ProbabilityMeasure.measure_compl_cthickening_le_of_levyProkhorovEDist_lt
    {μ ν : ProbabilityMeasure X} {δ : ℝ≥0∞} {K : Set X} (hK : IsClosed K)
    (h : levyProkhorovEDist μ.toMeasure ν.toMeasure < δ) (hμ : μ.toMeasure Kᶜ ≤ δ) :
    ν.toMeasure (cthickening δ.toReal K)ᶜ ≤ 2 * δ := by
  have h1 : μ.toMeasure K ≤ ν.toMeasure (cthickening δ.toReal K) + δ :=
    (left_measure_le_of_levyProkhorovEDist_lt h hK.measurableSet).trans <| by
      gcongr
      exact thickening_subset_cthickening _ _
  have h2 : 1 ≤ μ.toMeasure K + μ.toMeasure Kᶜ := by
    rw [measure_add_measure_compl hK.measurableSet, measure_univ]
  rw [prob_compl_eq_one_sub isClosed_cthickening.measurableSet]
  refine tsub_le_iff_left.2 (h2.trans ?_)
  calc μ.toMeasure K + μ.toMeasure Kᶜ
      ≤ ν.toMeasure (cthickening δ.toReal K) + δ + δ := by gcongr
    _ = ν.toMeasure (cthickening δ.toReal K) + 2 * δ := by rw [two_mul, add_assoc]

/-- In a complete metric space, the intersection of closed thickenings of compact sets, by radii
that tend to `0`, is compact. -/
lemma _root_.IsCompact.iInter_cthickening {X : Type*} [PseudoMetricSpace X] [CompleteSpace X]
    {K : ℕ → Set X} (hK : ∀ m, IsCompact (K m)) {r : ℕ → ℝ} (hr0 : ∀ m, 0 ≤ r m)
    (hr : Tendsto r atTop (𝓝 0)) : IsCompact (⋂ m, cthickening (r m) (K m)) := by
  refine isCompact_iff_totallyBounded_isComplete.2
    ⟨?_, (isClosed_iInter fun m ↦ isClosed_cthickening).isComplete⟩
  refine Metric.totallyBounded_iff.2 fun ε hε ↦ ?_
  obtain ⟨m, hm⟩ := (hr.eventually_lt_const (half_pos hε)).exists
  obtain ⟨t, -, ht, htK⟩ := (hK m).finite_cover_balls (half_pos hε)
  refine ⟨t, ht, fun x hx ↦ ?_⟩
  have hxm := mem_iInter.1 hx m
  rw [(hK m).cthickening_eq_biUnion_closedBall (hr0 m)] at hxm
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 hxm
  obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (htK hy)
  refine mem_iUnion₂.2 ⟨z, hz, ?_⟩
  rw [mem_ball] at hyz ⊢
  rw [mem_closedBall] at hxy
  linarith [dist_triangle x y z]

/-- The terms of a Cauchy sequence of probability measures, for the Lévy–Prokhorov distance on a
complete separable metric space, form a tight set. -/
lemma LevyProkhorov.isTightMeasureSet_range_of_cauchySeq {X : Type*} [MeasurableSpace X]
    [PseudoMetricSpace X] [BorelSpace X] [CompleteSpace X] [SecondCountableTopology X]
    {u : ℕ → LevyProkhorov (ProbabilityMeasure X)} (hu : CauchySeq u) :
    IsTightMeasureSet (range fun n ↦ (u n).toMeasure.toMeasure) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨δ, hδ0, hδ⟩ := ENNReal.exists_pos_sum_of_countable' (ENNReal.half_pos hε.ne').ne' ℕ
  have hδtop (m : ℕ) : δ m ≠ ∞ := ne_top_of_tsum_ne_top hδ.ne_top m
  -- One compact set whose thickening carries all the laws but a mass `2 * δ m`.
  have key (m : ℕ) : ∃ K : Set X, IsCompact K ∧
      ∀ n, (u n).toMeasure.toMeasure (cthickening (δ m).toReal K)ᶜ ≤ 2 * δ m := by
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff'.1 hu (δ m) (hδ0 m)
    have hsing (n : ℕ) : ∃ K : Set X, IsCompact K ∧ (u n).toMeasure.toMeasure Kᶜ ≤ δ m := by
      obtain ⟨K, hK, hKμ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1
        (isTightMeasureSet_singleton (μ := (u n).toMeasure.toMeasure)) (δ m) (hδ0 m)
      exact ⟨K, hK, hKμ _ rfl⟩
    choose K hK hKμ using hsing
    have hsub {n : ℕ} (hn : n ≤ N) : K n ⊆ ⋃ i ∈ Iic N, K i :=
      subset_biUnion_of_mem (u := K) hn
    refine ⟨closure (⋃ i ∈ Iic N, K i),
      ((finite_Iic N).isCompact_biUnion fun i _ ↦ hK i).closure, fun n ↦ ?_⟩
    rcases le_total n N with hn | hn
    · calc (u n).toMeasure.toMeasure (cthickening (δ m).toReal (closure (⋃ i ∈ Iic N, K i)))ᶜ
          ≤ (u n).toMeasure.toMeasure (K n)ᶜ := by
            gcongr
            exact (hsub hn).trans (subset_closure.trans (self_subset_cthickening _))
        _ ≤ δ m := hKμ n
        _ ≤ 2 * δ m := le_mul_of_one_le_left' one_le_two
    · refine ProbabilityMeasure.measure_compl_cthickening_le_of_levyProkhorovEDist_lt
        isClosed_closure (μ := (u N).toMeasure) ?_ ?_
      · rw [levyProkhorovEDist_comm]
        exact hN n hn
      · refine (measure_mono ?_).trans (hKμ N)
        exact compl_subset_compl.2 ((hsub le_rfl).trans subset_closure)
  choose K hK hKμ using key
  refine ⟨⋂ m, cthickening (δ m).toReal (K m), IsCompact.iInter_cthickening hK
    (fun m ↦ ENNReal.toReal_nonneg) ?_, ?_⟩
  · rw [← ENNReal.toReal_zero]
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hδ.ne_top)
  rintro _ ⟨n, rfl⟩
  calc (u n).toMeasure.toMeasure (⋂ m, cthickening (δ m).toReal (K m))ᶜ
      ≤ ∑' m, (u n).toMeasure.toMeasure (cthickening (δ m).toReal (K m))ᶜ := by
        rw [compl_iInter]
        exact measure_iUnion_le _
    _ ≤ ∑' m, 2 * δ m := tsum_le_tsum fun m ↦ hKμ m n
    _ = 2 * ∑' m, δ m := ENNReal.tsum_mul_left
    _ ≤ 2 * (ε / 2) := by gcongr
    _ = ε := ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top

end Metric

/-- The Lévy–Prokhorov distance on the probability measures on a complete separable metric space
is complete; see Chapter II, Section 6 of [Par67]. -/
instance LevyProkhorov.instCompleteSpaceProbabilityMeasure [MetricSpace X] [BorelSpace X]
    [CompleteSpace X] [SecondCountableTopology X] :
    CompleteSpace (LevyProkhorov (ProbabilityMeasure X)) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hT := isTightMeasureSet_range_of_cauchySeq hu
  have hcomp : IsCompact (closure (range fun n ↦ (u n).toMeasure)) := by
    refine isCompact_closure_of_isTightMeasureSet (hT.subset ?_)
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  obtain ⟨μ, -, φ, hφ, hμ⟩ :=
    hcomp.isSeqCompact fun n ↦ subset_closure (mem_range_self (f := fun n ↦ (u n).toMeasure) n)
  refine ⟨LevyProkhorov.ofMeasure μ, tendsto_nhds_of_cauchySeq_of_subseq hu hφ.tendsto_atTop ?_⟩
  exact (LevyProkhorov.continuous_ofMeasure_probabilityMeasure.tendsto μ).comp hμ

/-- The probability measures on a Polish space, with the topology of weak convergence, form a
Polish space [Kec95, Theorem 17.23]. -/
instance instPolishSpaceProbabilityMeasure [TopologicalSpace X] [PolishSpace X] [BorelSpace X] :
    PolishSpace (ProbabilityMeasure X) := by
  let := upgradeIsCompletelyMetrizable X
  let e := LevyProkhorov.probabilityMeasureHomeomorph (Ω := X)
  have : SecondCountableTopology (LevyProkhorov (ProbabilityMeasure X)) :=
    e.symm.isEmbedding.secondCountableTopology
  exact e.isClosedEmbedding.polishSpace

/-- The probability measures on a standard Borel space, with the Giry σ-algebra, form a standard
Borel space. -/
instance instStandardBorelSpaceProbabilityMeasure [StandardBorelSpace X] :
    StandardBorelSpace (ProbabilityMeasure X) := by
  let := upgradeStandardBorel X
  infer_instance

end MeasureTheory
