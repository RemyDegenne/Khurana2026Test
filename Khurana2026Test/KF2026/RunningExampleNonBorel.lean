/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Khurana2026Test.KF2026.Defs
import Khurana2026Test.KF2026.BoundedMean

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

/-- `h_m` takes the value `a` at `m (1 - a)`, for `a ≥ 0`. -/
lemma hingeMap_mul_one_sub {m a : ℝ} (hm : m ∈ Ioo 0 1) (ha : 0 ≤ a) :
    hingeMap m (m * (1 - a)) = a := by
  have h1 : 0 < 1 - m := by linarith [hm.2]
  have h2 : (m - m * (1 - a)) / m = a := by field_simp [hm.1.ne']; ring
  rw [hingeMap, h2]
  refine max_eq_left (le_trans (div_nonpos_of_nonpos_of_nonneg ?_ h1.le) ha)
  nlinarith [mul_nonneg hm.1.le ha]

/-- `h_m` takes the value `a` at `m + (1 - m) a`, for `a ≥ 0`. -/
lemma hingeMap_add_mul {m a : ℝ} (hm : m ∈ Ioo 0 1) (ha : 0 ≤ a) :
    hingeMap m (m + (1 - m) * a) = a := by
  have h1 : 0 < 1 - m := by linarith [hm.2]
  have h2 : (m + (1 - m) * a - m) / (1 - m) = a := by field_simp [h1.ne']; ring
  rw [hingeMap, h2]
  refine max_eq_right (le_trans (div_nonpos_of_nonpos_of_nonneg ?_ hm.1.le) ha)
  nlinarith [mul_nonneg h1.le ha]

/-- For `a ∈ [0, 1]`, a law on `[0, 1]` with mean `m` gives mass `1` to `{h_m = a}`: the law
`Q_a = (1 - m) δ_{m (1 - a)} + m δ_{m + (1 - m) a}` of [KF26, §3.1]. -/
lemma exists_mem_boundedMeanLaws_lintegral_hingeMap {m a : ℝ} (hm : m ∈ Ioo 0 1)
    (ha : a ∈ Icc 0 1) :
    ∃ Q ∈ boundedMeanLaws m, ∀ g : ℝ → ℝ≥0∞,
      ∫⁻ y : unitInterval, g (hingeMap m y) ∂Q.toMeasure = g a := by
  have h1 : 0 < 1 - m := by linarith [hm.2]
  have h2 : 0 ≤ 1 - a := by linarith [ha.2]
  have hx : m * (1 - a) ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hm.1.le h2, by nlinarith [hm.1, ha.1]⟩
  have hy : m + (1 - m) * a ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [hm.1, ha.1], by nlinarith [ha.2]⟩
  refine ⟨twoPointLaw ⟨1 - m, h1.le, by linarith [hm.1]⟩ ⟨_, hx⟩ ⟨_, hy⟩, ?_, fun g ↦ ?_⟩
  · simp only [boundedMeanLaws, mem_ofPred_eq, integral_twoPointLaw]
    ring
  · rw [lintegral_twoPointLaw]
    simp only [hingeMap_mul_one_sub hm ha.1, hingeMap_add_mul hm ha.1]
    rw [← add_mul, ofReal_add_ofReal_eq_one h1.le (by linarith [hm.1]) (by ring), one_mul]

/-- **A Borel payoff with a non-Borel Snell step** [KF26, §3.1, running example]: the one-step upper
expectation of `1{(y₁, h_m(y₂)) ∈ B}` is the indicator of the projection of `B`. -/
theorem running_example_non_borel {m : ℝ} (hm : m ∈ Ioo 0 1) {B : Set (ℝ × ℝ)}
    (hB : B ⊆ Icc 0 1 ×ˢ Icc 0 1) :
    upperExp (fun _ _ ↦ boundedMeanLaws m) 1
        (fun x ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((x 0 : ℝ), hingeMap m (x 1))) =
      fun s ↦ (Prod.fst '' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) (s 0 : ℝ) := by
  funext s
  have h0 (y : unitInterval) : Fin.snoc (α := fun _ ↦ unitInterval) s y 0 = s 0 :=
    Fin.snoc_castSucc (α := fun _ ↦ unitInterval) y s 0
  have h1 (y : unitInterval) : Fin.snoc (α := fun _ ↦ unitInterval) s y 1 = y :=
    Fin.snoc_last (α := fun _ ↦ unitInterval) y s
  simp only [upperExp, h0, h1]
  by_cases hs : (s 0 : ℝ) ∈ Prod.fst '' B
  · rw [indicator_of_mem hs]
    obtain ⟨⟨x, a⟩, hxa, hx : x = s 0⟩ := hs
    rw [hx] at hxa
    refine le_antisymm (iSup₂_le fun Q _ ↦ ?_) ?_
    · refine (lintegral_mono fun y ↦ indicator_le_self' (fun _ _ ↦ zero_le) _).trans ?_
      simp
    · obtain ⟨Q, hQ, hQa⟩ := exists_mem_boundedMeanLaws_lintegral_hingeMap hm (hB hxa).2
      refine le_iSup₂_of_le Q hQ ?_
      rw [hQa fun a ↦ B.indicator (fun _ ↦ 1) ((s 0 : ℝ), a), indicator_of_mem hxa]
  · have hB' (a : ℝ) : ((s 0 : ℝ), a) ∉ B := fun h ↦ hs ⟨_, h, rfl⟩
    simp [hB']

end Khurana2026Test
