/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Khurana2026Test.KF2026.Lemma3_1
public import Khurana2026Test.KF2026.Proposition4_2
public import LMLExplore.EValues.EProcess.Basic
public import LMLExplore.Probability.Martingale.TestSupermartingale
public import LMLExplore.Probability.Process.Filtration

/-!
# Proposition 4.3: the alternating Snell–reflection construction

For an analytic local model `K`, every e-process `E` for `P_K` whose values are Borel functions of
the history is dominated, at every history, by a Borel process `G` with `G_0 ≤ 1` that satisfies the
one-step inequalities `T_t G_{t+1} ≤ G_t` at every history; `G` is then a test supermartingale for
`P_K` [KF26, Proposition 4.3]. The e-process is LMLExplore's `IsEProcess`, valid at the bounded
stopping times, which the paper's e-processes are.

The process `G` is the limit of an increasing sequence of Borel processes that starts from `E`. Each
one is the reflection (Proposition 4.2 of [KF26]) of the robust Snell envelope (Theorem 3.4 of
[KF26]) of the previous one. The envelopes satisfy the one-step inequalities, and the reflections
are Borel.

## Main statements

* `isTestSupermartingale_of_upperExp_le`: a Borel process with `G_0 ≤ 1` and the one-step
  inequalities is a test supermartingale for `P_K`.
* `exists_measurable_upperExp_le`: the construction, from a Borel process whose robust stopped value
  is at most a constant `c`.
* `proposition_4_3`: the statement of [KF26, Proposition 4.3].

## References

* [KF26] D. Khurana and R. Frongillo, *Test supermartingales are complete for locally defined
  sequential hypotheses*, version of August 30, 2026.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Khurana2026Test

variable {Y : Type*} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {K : (t : ℕ) → (Fin t → Y) → Set (ProbabilityMeasure Y)}

omit [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y] in
/-- A Borel process `G` with `G_0 ≤ 1` and `T_t G_{t+1} ≤ G_t` at every history is a test
supermartingale for `P_K`: the last step of [KF26, proof of Proposition 4.3]. -/
lemma isTestSupermartingale_of_upperExp_le [MeasurableSpace.CountablyGenerated Y]
    {G : (t : ℕ) → (Fin t → Y) → ℝ≥0∞} (hG : ∀ t, Measurable (G t)) (hG0 : G 0 ![] ≤ 1)
    (h : ∀ t s, upperExp K t (G (t + 1)) s ≤ G t s) :
    IsTestSupermartingale (fun t ω ↦ G t (history t ω)) Filtration.piLT (localNull K) := by
  refine ⟨⟨fun t ↦ ?_, ?_⟩, ?_⟩
  · rw [piLT_eq_comap_history]
    exact (hG t).comp (comap_measurable _)
  · rintro P ⟨κ, hκ, hP⟩ t s hs
    rw [piLT_eq_comap_history] at hs
    obtain ⟨A, hA, rfl⟩ := hs
    exact hP.setLIntegral_history_succ_le hκ (hG (t + 1)).universallyMeasurable (h t)
      hA.universallyMeasurableSet
  · rintro P ⟨κ, hκ, hP⟩
    have := hP.isProbabilityMeasure
    have h0 (ω : ℕ → Y) : history 0 ω = ![] := Subsingleton.elim _ _
    simpa [h0] using hG0

omit [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y] [MeasurableSpace Y] in
/-- Every tuple is the history of a path. -/
lemma history_surjective [Nonempty Y] (t : ℕ) : Function.Surjective (history (Y := Y) t) := by
  intro s
  refine ⟨fun n ↦ if h : n < t then s ⟨n, h⟩ else Classical.arbitrary Y, ?_⟩
  ext i
  simp [history]

omit [TopologicalSpace Y] [PolishSpace Y] [BorelSpace Y] in
/-- A process given by functions of the histories is adapted to the filtration of the past only if
these functions are measurable. -/
lemma measurable_of_adapted_history [Nonempty Y] {β : Type*} [MeasurableSpace β]
    {E : (t : ℕ) → (Fin t → Y) → β}
    (hE : Adapted Filtration.piLT fun t ω ↦ E t (history t ω)) (t : ℕ) : Measurable (E t) := by
  intro s hs
  have h := hE t hs
  rw [piLT_eq_comap_history] at h
  obtain ⟨A, hA, hAs⟩ := h
  have h_eq : A = E t ⁻¹' s := (history_surjective t).preimage_injective hAs
  exact h_eq ▸ hA

/-- One step of the alternating construction: for a Borel process `E` with robust stopped value at
most `c`, a process `M ≥ E` (the robust Snell envelope) with the one-step inequalities, and a Borel
process `F ≥ M` (its reflection) with robust stopped value at most `c`
[KF26, proof of Proposition 4.3]. -/
lemma exists_snell_reflection (hK : IsAnalyticLocalModel K) {E : (t : ℕ) → (Fin t → Y) → ℝ≥0∞}
    (hE : ∀ t, Measurable (E t)) {c : ℝ≥0∞} (hc : robustStoppedValue K E ≤ c) :
    ∃ M F : (t : ℕ) → (Fin t → Y) → ℝ≥0∞, (∀ t s, E t s ≤ M t s) ∧ (∀ t s, M t s ≤ F t s) ∧
      (∀ t s, upperExp K t (M (t + 1)) s ≤ M t s) ∧ (∀ t, Measurable (F t)) ∧
      robustStoppedValue K F ≤ c := by
  obtain ⟨hM, hEM, hM0, hM_le, -⟩ := theorem_3_4 hK (fun t ↦ (hE t).upperSemiAnalytic) hc
  obtain ⟨F, hF, hMF, hF0, hFv⟩ := proposition_4_2 hK hM
    (robustStoppedValue_le_of_upperExp_le (fun t ↦ (hM t).universallyMeasurable) hM_le)
  exact ⟨snell K E, F, hEM, hMF, hM_le, hF, hFv.trans (hF0.le.trans hM0)⟩

/-- **The alternating Snell–reflection construction**, for a Borel process `E` with robust stopped
value at most a constant `c`: some Borel process `G ≥ E` has `G_0 ≤ c` and satisfies the one-step
inequalities `T_t G_{t+1} ≤ G_t` at every history [KF26, proof of Proposition 4.3]. -/
lemma exists_measurable_upperExp_le (hK : IsAnalyticLocalModel K)
    {E : (t : ℕ) → (Fin t → Y) → ℝ≥0∞} (hE : ∀ t, Measurable (E t)) {c : ℝ≥0∞}
    (hc : robustStoppedValue K E ≤ c) :
    ∃ G : (t : ℕ) → (Fin t → Y) → ℝ≥0∞, (∀ t, Measurable (G t)) ∧ G 0 ![] ≤ c ∧
      (∀ t s, E t s ≤ G t s) ∧ ∀ t s, upperExp K t (G (t + 1)) s ≤ G t s := by
  -- the sequence of the reflected processes
  let S := {E : (t : ℕ) → (Fin t → Y) → ℝ≥0∞ //
    (∀ t, Measurable (E t)) ∧ robustStoppedValue K E ≤ c}
  choose M F hEM hMF hM_le hF hFc using fun E : S ↦
    exists_snell_reflection hK E.property.1 E.property.2
  let e : ℕ → S := fun n ↦ (fun E ↦ ⟨F E, hF E, hFc E⟩)^[n] ⟨E, hE, hc⟩
  have he (n : ℕ) : (e (n + 1)).val = F (e n) := by
    simp only [e, Function.iterate_succ_apply']
  have he_mono : Monotone fun n ↦ (e n).val := by
    refine monotone_nat_of_le_succ fun n t s ↦ ?_
    rw [he]
    exact (hEM (e n) t s).trans (hMF (e n) t s)
  refine ⟨fun t s ↦ ⨆ n, (e n).val t s, fun t ↦ .iSup fun n ↦ (e n).property.1 t,
    iSup_le fun n ↦ ?_, fun t s ↦ le_iSup (fun n ↦ (e n).val t s) 0, fun t s ↦ ?_⟩
  · exact (apply_zero_le_robustStoppedValue hK _).trans (e n).property.2
  · rw [← iSup_upperExp (fun n ↦ ((e n).property.1 (t + 1)).upperSemiAnalytic)
      fun m n hmn ↦ he_mono hmn (t + 1)]
    refine iSup_le fun n ↦ le_trans ?_ (le_iSup (fun n ↦ (e n).val t s) (n + 1))
    calc upperExp K t ((e n).val (t + 1)) s
        ≤ upperExp K t (M (e n) (t + 1)) s := upperExp_mono (hEM (e n) (t + 1)) s
      _ ≤ M (e n) t s := hM_le (e n) t s
      _ ≤ (e (n + 1)).val t s := by
          rw [he]
          exact hMF (e n) t s

/-- **The alternating Snell–reflection construction** [KF26, Proposition 4.3]. -/
theorem proposition_4_3 (hK : IsAnalyticLocalModel K) {E : (t : ℕ) → (Fin t → Y) → ℝ≥0∞}
    (hE : IsEProcess (fun t ω ↦ E t (history t ω)) Filtration.piLT (localNull K)) :
    ∃ G : (t : ℕ) → (Fin t → Y) → ℝ≥0∞, (∀ t, Measurable (G t)) ∧ G 0 ![] ≤ 1 ∧
      (∀ t s, E t s ≤ G t s) ∧ (∀ t s, upperExp K t (G (t + 1)) s ≤ G t s) ∧
      IsTestSupermartingale (fun t ω ↦ G t (history t ω)) Filtration.piLT (localNull K) := by
  -- the local model gives a law on `Y`, which is thus nonempty
  have : Nonempty Y := ((hK 0).1 ![]).some.nonempty
  obtain ⟨G, hG, hG0, hEG, hG_le⟩ :=
    exists_measurable_upperExp_le hK (measurable_of_adapted_history hE.adapted) (lemma_3_1 hE)
  exact ⟨G, hG, hG0, hEG, hG_le, isTestSupermartingale_of_upperExp_le hG hG0 hG_le⟩

end Khurana2026Test
