/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Khurana2026Test.KF2026.PathLaw
public import Mathlib.Probability.Process.HittingTime

/-!
# Bounded universally measurable stopping times

For a bounded universally measurable stopping time `τ` (`IsBoundedUnivStoppingTime`), the events
`{τ ≤ t}` are universally measurable conditions on the history of length `t`. The Snell arguments
of [KF26, §3] stop at such times, and not at the stopping times of the filtration of the past. Under
one probability measure the two notions agree up to null sets [KF26, Lemma B.1], so that an
e-process, valid at the stopping times of the filtration, is also valid at the universally
measurable ones.

## Main definitions

* `firstContact M E N`: the first time `t ≤ N` at which two processes agree on the history of length
  `t`, and `N` if there is none [KF26, Lemma B.5].

## Main statements

* `IsBoundedUnivStoppingTime.exists_isStoppingTime_ae_eq`: the Borel modification of a bounded
  universally measurable stopping time [KF26, Lemma B.1].
* `IsBoundedUnivStoppingTime.universallyMeasurable_stoppedValue`: the value at such a time of a
  process of universally measurable functions of the histories is universally measurable.
* `isBoundedUnivStoppingTime_hittingBtwn`, `isBoundedUnivStoppingTime_const`: hitting times before a
  horizon, and constant times, are bounded universally measurable stopping times.
* `isBoundedUnivStoppingTime_firstContact`: so is the first contact time [KF26, Lemma B.5].
* `apply_firstContact_eq`, `apply_ne_of_lt_firstContact`: two processes agree at their first contact
  time, when they agree at the horizon, and do not agree before.
* `robustStoppedValue_le_iff`, `le_robustStoppedValue`: the robust stopped value as a supremum over
  the `K`-selections and the bounded universally measurable stopping times.

## References

* [KF26] D. Khurana and R. Frongillo, *Test supermartingales are complete for locally defined
  sequential hypotheses*, version of August 30, 2026.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Khurana2026Test

variable {Y : Type*} [MeasurableSpace Y]

/-! ### Events of the past -/

/-- An event that is a universally measurable condition on the history of length `j` is one on every
longer history. -/
lemma exists_preimage_history_eq {j t : ℕ} (hjt : j ≤ t) {A : Set (Fin j → Y)}
    (hA : UniversallyMeasurableSet A) :
    ∃ B : Set (Fin t → Y), UniversallyMeasurableSet B ∧ history j ⁻¹' A = history t ⁻¹' B := by
  have h_meas : Measurable fun (s : Fin t → Y) (i : Fin j) ↦ s (Fin.castLE hjt i) :=
    .of_eval fun i ↦ measurable_pi_apply _
  exact ⟨_, hA.preimage h_meas.universallyMeasurable, rfl⟩

namespace IsBoundedUnivStoppingTime

variable {τ : (ℕ → Y) → ℕ}

/-- The event that a bounded universally measurable stopping time is after `t` is a universally
measurable condition on the history of length `t`. -/
lemma exists_setOf_lt_eq (hτ : IsBoundedUnivStoppingTime τ) (t : ℕ) :
    ∃ A : Set (Fin t → Y), UniversallyMeasurableSet A ∧ {ω | t < τ ω} = history t ⁻¹' A := by
  obtain ⟨A, hA, h⟩ := hτ.2 t
  refine ⟨Aᶜ, hA.compl, ?_⟩
  rw [preimage_compl, ← h]
  ext ω
  simp

/-- The event that a bounded universally measurable stopping time is equal to `t` is a universally
measurable condition on the history of length `t`. -/
lemma exists_setOf_eq_eq (hτ : IsBoundedUnivStoppingTime τ) (t : ℕ) :
    ∃ A : Set (Fin t → Y), UniversallyMeasurableSet A ∧ {ω | τ ω = t} = history t ⁻¹' A := by
  obtain ⟨A, hA, h⟩ := hτ.2 t
  cases t with
  | zero => exact ⟨A, hA, by simpa using h⟩
  | succ t =>
    obtain ⟨B, hB, h'⟩ := hτ.exists_setOf_lt_eq t
    obtain ⟨B', hB', hBB'⟩ := exists_preimage_history_eq t.le_succ hB
    refine ⟨A ∩ B', hA.inter hB', ?_⟩
    rw [preimage_inter, ← h, ← hBB', ← h']
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff]
    lia

/-- The value at a bounded universally measurable stopping time of a process given by universally
measurable functions of the histories is universally measurable. -/
lemma universallyMeasurable_stoppedValue (hτ : IsBoundedUnivStoppingTime τ) {β : Type*}
    [MeasurableSpace β] {E : (t : ℕ) → (Fin t → Y) → β} (hE : ∀ t, UniversallyMeasurable (E t)) :
    UniversallyMeasurable fun ω ↦ E (τ ω) (history (τ ω) ω) := by
  intro μ hμ s hs
  choose A hA hτA using hτ.exists_setOf_eq_eq
  have h : (fun ω ↦ E (τ ω) (history (τ ω) ω)) ⁻¹' s =
      ⋃ t, history t ⁻¹' (A t ∩ E t ⁻¹' s) := by
    ext ω
    simp only [mem_preimage, preimage_inter, ← hτA, mem_iUnion, mem_inter_iff, mem_ofPred_eq,
      exists_eq_left']
  rw [h]
  exact .iUnion fun t ↦ ((hA t).inter ((hE t).universallyMeasurableSet_preimage hs)).preimage
    (measurable_history t).universallyMeasurable μ hμ

/-- **Borel modification of a stopping time** [KF26, Lemma B.1]: under a probability measure `P` on
the paths, a bounded universally measurable stopping time is almost surely equal to a bounded
stopping time of the filtration of the past. -/
lemma exists_isStoppingTime_ae_eq (hτ : IsBoundedUnivStoppingTime τ) (P : Measure (ℕ → Y))
    [IsProbabilityMeasure P] :
    ∃ σ : (ℕ → Y) → ℕ, IsStoppingTime Filtration.piLT (fun ω ↦ (σ ω : WithTop ℕ)) ∧
      (∃ N, ∀ ω, σ ω ≤ N) ∧ σ =ᵐ[P] τ := by
  obtain ⟨⟨N, hN⟩, hτ⟩ := hτ
  choose A hA hτA using hτ
  -- measurable sets `B t` almost surely equal to the sets `A t` with `{τ ≤ t} = {history t ∈ A t}`
  choose B hAB hB hBA using fun t ↦
    ((hA t).nullMeasurableSet (P.map (history t))).exists_measurable_superset_ae_eq
  -- `σ` is the first time at which the history is in `B t`
  let u : ℕ → (ℕ → Y) → Prop := fun t ω ↦ history t ω ∈ B t
  have hu : Adapted Filtration.piLT u := by
    intro t
    rw [piLT_eq_comap_history]
    exact (measurable_mem.2 (hB t)).comp (comap_measurable _)
  refine ⟨hittingBtwn u {True} 0 N, hu.isStoppingTime_hittingBtwn (.singleton _),
    ⟨N, fun ω ↦ hittingBtwn_le ω⟩, ?_⟩
  have h_ae : ∀ᵐ ω ∂P, ∀ t, u t ω ↔ τ ω ≤ t := by
    rw [ae_all_iff]
    intro t
    filter_upwards [ae_of_ae_map (measurable_history t).aemeasurable (hBA t).mem_iff] with ω hω
    exact hω.trans (Set.ext_iff.1 (hτA t) ω).symm
  filter_upwards [h_ae] with ω hω
  have h_mem (t : ℕ) : u t ω ∈ ({True} : Set Prop) ↔ τ ω ≤ t := by simp [hω t]
  refine le_antisymm (hittingBtwn_le_of_mem zero_le (hN ω) ((h_mem _).2 le_rfl)) ?_
  exact (h_mem _).1 (hittingBtwn_mem_set ⟨τ ω, ⟨zero_le, hN ω⟩, (h_mem _).2 le_rfl⟩)

end IsBoundedUnivStoppingTime

/-! ### Hitting times -/

/-- The first time before `N` at which a process enters a measurable set, and `N` if there is none,
is a bounded universally measurable stopping time, when the values of the process at the times
`t < N` are universally measurable functions of the histories. -/
lemma isBoundedUnivStoppingTime_hittingBtwn {β : Type*} [MeasurableSpace β]
    {X : (t : ℕ) → (Fin t → Y) → β} {N : ℕ} (hX : ∀ t < N, UniversallyMeasurable (X t)) {s : Set β}
    (hs : MeasurableSet s) :
    IsBoundedUnivStoppingTime (hittingBtwn (fun t ω ↦ X t (history t ω)) s 0 N) := by
  refine ⟨⟨N, fun ω ↦ hittingBtwn_le ω⟩, fun t ↦ ?_⟩
  rcases le_or_gt N t with hNt | htN
  · refine ⟨univ, MeasurableSet.univ.universallyMeasurableSet, ?_⟩
    simpa [Set.ext_iff] using fun ω ↦ (hittingBtwn_le ω).trans hNt
  · choose B hB hXB using fun j : Fin (t + 1) ↦
      exists_preimage_history_eq (Nat.lt_succ_iff.1 j.isLt)
        ((hX j (by lia)).universallyMeasurableSet_preimage hs)
    refine ⟨⋃ j, B j, .iUnion hB, ?_⟩
    ext ω
    simp only [mem_ofPred_eq, hittingBtwn_le_iff_of_lt t htN, preimage_iUnion, ← hXB, mem_iUnion,
      mem_preimage]
    exact ⟨fun ⟨j, hj, h⟩ ↦ ⟨⟨j, Nat.lt_succ_iff.2 hj.2⟩, h⟩,
      fun ⟨j, h⟩ ↦ ⟨j, ⟨zero_le, Nat.lt_succ_iff.1 j.isLt⟩, h⟩⟩

/-- A constant time is a bounded universally measurable stopping time. -/
lemma isBoundedUnivStoppingTime_const (N : ℕ) :
    IsBoundedUnivStoppingTime fun _ : ℕ → Y ↦ N := by
  refine ⟨⟨N, fun _ ↦ le_rfl⟩, fun t ↦ ⟨{_s | N ≤ t}, ?_, rfl⟩⟩
  exact (MeasurableSet.const _).universallyMeasurableSet

/-- The **first contact time** of two processes before the horizon `N` [KF26, Lemma B.5]: the first
time `t ≤ N` at which they agree on the history of length `t`, and `N` if there is none. -/
noncomputable def firstContact (M E : (t : ℕ) → (Fin t → Y) → ℝ≥0∞) (N : ℕ) : (ℕ → Y) → ℕ :=
  hittingBtwn (fun t ω ↦ (M t (history t ω), E t (history t ω))) (diagonal ℝ≥0∞) 0 N

variable {M E : (t : ℕ) → (Fin t → Y) → ℝ≥0∞} {N : ℕ}

omit [MeasurableSpace Y] in
/-- The first contact time before the horizon `N` is at most `N`. -/
lemma firstContact_le (ω : ℕ → Y) : firstContact M E N ω ≤ N :=
  hittingBtwn_le ω

omit [MeasurableSpace Y] in
/-- Two processes that agree at the horizon agree at their first contact time. -/
lemma apply_firstContact_eq (hN : M N = E N) (ω : ℕ → Y) :
    M (firstContact M E N ω) (history (firstContact M E N ω) ω) =
      E (firstContact M E N ω) (history (firstContact M E N ω) ω) :=
  hittingBtwn_mem_set (u := fun t ω ↦ (M t (history t ω), E t (history t ω)))
    (s := diagonal ℝ≥0∞) ⟨N, ⟨zero_le, le_rfl⟩, congrFun hN _⟩

omit [MeasurableSpace Y] in
/-- Two processes do not agree before their first contact time. -/
lemma apply_ne_of_lt_firstContact {t : ℕ} {ω : ℕ → Y} (ht : t < firstContact M E N ω) :
    M t (history t ω) ≠ E t (history t ω) :=
  notMem_of_lt_hittingBtwn (u := fun t ω ↦ (M t (history t ω), E t (history t ω)))
    (s := diagonal ℝ≥0∞) ht zero_le

/-- **The first contact time is a stopping time** [KF26, Lemma B.5]: the first contact time before
the horizon `N` of two processes that are universally measurable functions of the histories is a
bounded universally measurable stopping time. The paper also assumes that the processes agree at
time `N`, which is needed only for `apply_firstContact_eq`. -/
lemma isBoundedUnivStoppingTime_firstContact (hM : ∀ t < N, UniversallyMeasurable (M t))
    (hE : ∀ t < N, UniversallyMeasurable (E t)) :
    IsBoundedUnivStoppingTime (firstContact M E N) :=
  isBoundedUnivStoppingTime_hittingBtwn (X := fun t s ↦ (M t s, E t s))
    (fun t ht ↦ (hM t ht).prodMk (hE t ht)) measurableSet_diagonal

/-! ### The robust stopped value -/

variable {K : (t : ℕ) → (Fin t → Y) → Set (ProbabilityMeasure Y)}

/-- The robust stopped value is at most `c` if and only if, under the path law of every
`K`-selection, the mean of the process at every bounded universally measurable stopping time is. -/
lemma robustStoppedValue_le_iff {c : ℝ≥0∞} :
    robustStoppedValue K E ≤ c ↔ ∀ κ, IsSelection K κ → ∀ P, IsPathLaw κ P → ∀ τ,
      IsBoundedUnivStoppingTime τ → ∫⁻ ω, E (τ ω) (history (τ ω) ω) ∂P ≤ c := by
  simp only [robustStoppedValue, iSup_le_iff]

/-- Under the path law of a `K`-selection, the mean of a process at a bounded universally measurable
stopping time is at most its robust stopped value. -/
lemma le_robustStoppedValue {κ : (t : ℕ) → (Fin t → Y) → ProbabilityMeasure Y}
    (hκ : IsSelection K κ) {P : Measure (ℕ → Y)} (hP : IsPathLaw κ P) {τ : (ℕ → Y) → ℕ}
    (hτ : IsBoundedUnivStoppingTime τ) :
    ∫⁻ ω, E (τ ω) (history (τ ω) ω) ∂P ≤ robustStoppedValue K E :=
  robustStoppedValue_le_iff.1 le_rfl κ hκ P hP τ hτ

end Khurana2026Test
