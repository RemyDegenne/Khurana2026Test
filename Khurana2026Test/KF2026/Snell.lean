/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Khurana2026Test.KF2026.Lemma3_2
public import Khurana2026Test.KF2026.StoppingTime

/-!
# Robust Snell envelopes

The finite-horizon and infinite-horizon robust Snell envelopes of a process `E`, `finiteSnell` and
`snell`, are defined by a backward recursion with the one-step upper expectations `T_t` of a local
model `K` [KF26, Protocols 1 and 2]. This file has what follows from the recursion and from
Lemma 3.2 of [KF26], without the initial-value bound (Proposition 3.3 of [KF26]): the recursion
equations, monotonicity in the horizon and in the process, upper semianalyticity, continuity along
increasing sequences of processes, and the one-step inequalities `T_t M_{t+1} ≤ M_t`.

It also has the optional stopping theorem for the one-step inequalities: a process `G` with
`T_t G_{t+1} ≤ G_t` at every history has robust stopped value at most `G_0`.

## Main statements

* `finiteSnell_of_le`, `finiteSnell_of_lt`: the recursion of the finite-horizon envelopes.
* `upperSemiAnalytic_finiteSnell`, `upperSemiAnalytic_snell`: the envelopes of an upper
  semianalytic process are upper semianalytic.
* `upperExp_snell_le`: the one-step inequalities of the infinite-horizon envelope [KF26, (5)].
* `robustStoppedValue_le_of_upperExp_le`: bounded optional sampling for the one-step inequalities.
* `apply_zero_le_robustStoppedValue`: the time-zero value is at most the robust stopped value.

## References

* [KF26] D. Khurana and R. Frongillo, *Test supermartingales are complete for locally defined
  sequential hypotheses*, version of August 30, 2026.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Khurana2026Test

/-! ### The recursion -/

section Recursion

variable {Y : Type*} [MeasurableSpace Y] {K : (t : ℕ) → (Fin t → Y) → Set (ProbabilityMeasure Y)}
  {E F : (t : ℕ) → (Fin t → Y) → ℝ≥0∞} {N N' t : ℕ}

lemma snellAux_zero : snellAux K E 0 = E := rfl

lemma snellAux_succ (k t : ℕ) (s : Fin t → Y) :
    snellAux K E (k + 1) t s = max (E t s) (upperExp K t (snellAux K E k (t + 1)) s) := rfl

/-- The finite-horizon robust Snell envelope is the process itself from the horizon on. -/
lemma finiteSnell_of_le (h : N ≤ t) : finiteSnell K E N t = E t := by
  ext s
  rw [finiteSnell, Nat.sub_eq_zero_of_le h, snellAux_zero]

/-- The recursion of the finite-horizon robust Snell envelope [KF26, Protocol 1]. -/
lemma finiteSnell_of_lt (h : t < N) (s : Fin t → Y) :
    finiteSnell K E N t s = max (E t s) (upperExp K t (finiteSnell K E N (t + 1)) s) := by
  have h' : N - t = (N - (t + 1)) + 1 := by lia
  rw [finiteSnell, h', snellAux_succ]
  rfl

lemma snellAux_mono (hEF : ∀ t s, E t s ≤ F t s) (k t : ℕ) (s : Fin t → Y) :
    snellAux K E k t s ≤ snellAux K F k t s := by
  induction k generalizing t with
  | zero => exact hEF t s
  | succ k ih =>
    exact max_le_max (hEF t s) (upperExp_mono (fun s' ↦ ih (t + 1) s') s)

lemma snellAux_le_succ (k t : ℕ) (s : Fin t → Y) :
    snellAux K E k t s ≤ snellAux K E (k + 1) t s := by
  induction k generalizing t with
  | zero => exact le_max_left _ _
  | succ k ih => exact max_le_max le_rfl (upperExp_mono (fun s' ↦ ih (t + 1) s') s)

/-- The finite-horizon robust Snell envelopes are monotone in the horizon [KF26, §3.3]. -/
lemma finiteSnell_mono_horizon (hN : N ≤ N') (t : ℕ) (s : Fin t → Y) :
    finiteSnell K E N t s ≤ finiteSnell K E N' t s :=
  monotone_nat_of_le_succ (f := fun k ↦ snellAux K E k t s) (fun k ↦ snellAux_le_succ k t s)
    (Nat.sub_le_sub_right hN t)

/-- The finite-horizon robust Snell envelopes are monotone in the process. -/
lemma finiteSnell_mono (hEF : ∀ t s, E t s ≤ F t s) (N t : ℕ) (s : Fin t → Y) :
    finiteSnell K E N t s ≤ finiteSnell K F N t s :=
  snellAux_mono hEF _ t s

/-- The finite-horizon robust Snell envelopes dominate the process. -/
lemma le_finiteSnell (N t : ℕ) (s : Fin t → Y) : E t s ≤ finiteSnell K E N t s := by
  rw [← finiteSnell_of_le (K := K) (E := E) (Nat.zero_le t)]
  exact finiteSnell_mono_horizon (Nat.zero_le N) t s

/-- The finite-horizon robust Snell envelopes of a process bounded by a constant are bounded by
it. -/
lemma finiteSnell_le_const {L : ℝ≥0∞} (hE : ∀ t s, E t s ≤ L) (N t : ℕ) (s : Fin t → Y) :
    finiteSnell K E N t s ≤ L := by
  unfold finiteSnell
  induction N - t generalizing t with
  | zero => exact hE t s
  | succ k ih =>
    refine max_le (hE t s) (iSup₂_le fun Q _ ↦ ?_)
    exact (lintegral_mono fun y ↦ ih (t + 1) _).trans (by simp)

lemma finiteSnell_le_snell (N t : ℕ) (s : Fin t → Y) : finiteSnell K E N t s ≤ snell K E t s :=
  le_iSup (fun N ↦ finiteSnell K E N t s) N

/-- The infinite-horizon robust Snell envelope dominates the process [KF26, Theorem 3.4]. -/
lemma le_snell (t : ℕ) (s : Fin t → Y) : E t s ≤ snell K E t s :=
  (le_finiteSnell 0 t s).trans (finiteSnell_le_snell 0 t s)

end Recursion

/-! ### Envelopes of upper semianalytic processes -/

section UpperSemiAnalytic

variable {Y : Type*} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {K : (t : ℕ) → (Fin t → Y) → Set (ProbabilityMeasure Y)} {E : (t : ℕ) → (Fin t → Y) → ℝ≥0∞}

lemma upperSemiAnalytic_snellAux (hK : IsAnalyticLocalModel K) (hE : ∀ t, UpperSemiAnalytic (E t))
    (k t : ℕ) : UpperSemiAnalytic (snellAux K E k t) := by
  induction k generalizing t with
  | zero => exact hE t
  | succ k ih => exact (hE t).sup (upperSemiAnalytic_upperExp hK (ih (t + 1)))

/-- The finite-horizon robust Snell envelopes of an upper semianalytic process are upper
semianalytic, for an analytic local model. -/
lemma upperSemiAnalytic_finiteSnell (hK : IsAnalyticLocalModel K)
    (hE : ∀ t, UpperSemiAnalytic (E t)) (N t : ℕ) : UpperSemiAnalytic (finiteSnell K E N t) :=
  upperSemiAnalytic_snellAux hK hE (N - t) t

/-- The infinite-horizon robust Snell envelope of an upper semianalytic process is upper
semianalytic, for an analytic local model [KF26, Theorem 3.4]. -/
lemma upperSemiAnalytic_snell (hK : IsAnalyticLocalModel K) (hE : ∀ t, UpperSemiAnalytic (E t))
    (t : ℕ) : UpperSemiAnalytic (snell K E t) :=
  .iSup fun N ↦ upperSemiAnalytic_finiteSnell hK hE N t

/-- The finite-horizon robust Snell envelopes are continuous along the increasing sequences of upper
semianalytic processes: the truncation step of the proof of [KF26, Proposition 3.3]. -/
lemma iSup_finiteSnell (hK : IsAnalyticLocalModel K) {F : ℕ → (t : ℕ) → (Fin t → Y) → ℝ≥0∞}
    (hF : ∀ m t, UpperSemiAnalytic (F m t)) (hF_mono : ∀ t s, Monotone fun m ↦ F m t s)
    (N t : ℕ) (s : Fin t → Y) :
    ⨆ m, finiteSnell K (F m) N t s = finiteSnell K (fun t s ↦ ⨆ m, F m t s) N t s := by
  unfold finiteSnell
  induction N - t generalizing t with
  | zero => rfl
  | succ k ih =>
    simp_rw [snellAux_succ, iSup_sup_eq]
    rw [iSup_upperExp (fun m ↦ upperSemiAnalytic_snellAux hK (hF m) k (t + 1))
      fun m n hmn s' ↦ snellAux_mono (fun t s ↦ hF_mono t s hmn) k (t + 1) s']
    simp_rw [ih]

/-- The one-step inequalities of the infinite-horizon robust Snell envelope [KF26, (5)]. -/
lemma upperExp_snell_le (hK : IsAnalyticLocalModel K) (hE : ∀ t, UpperSemiAnalytic (E t)) (t : ℕ)
    (s : Fin t → Y) : upperExp K t (snell K E (t + 1)) s ≤ snell K E t s := by
  have h : upperExp K t (snell K E (t + 1)) s =
      ⨆ N, upperExp K t (finiteSnell K E N (t + 1)) s :=
    (iSup_upperExp (fun N ↦ upperSemiAnalytic_finiteSnell hK hE N (t + 1))
      (fun _ _ hN s' ↦ finiteSnell_mono_horizon hN (t + 1) s') s).symm
  rw [h]
  refine iSup_le fun N ↦ ?_
  calc upperExp K t (finiteSnell K E N (t + 1)) s
      ≤ upperExp K t (finiteSnell K E (max N (t + 1)) (t + 1)) s :=
        upperExp_mono (fun s' ↦ finiteSnell_mono_horizon (le_max_left _ _) (t + 1) s') s
    _ ≤ finiteSnell K E (max N (t + 1)) t s := by
        rw [finiteSnell_of_lt (by lia) s]
        exact le_max_right _ _
    _ ≤ snell K E t s := finiteSnell_le_snell _ t s

end UpperSemiAnalytic

/-! ### Optional stopping -/

section OptionalStopping

/-- One step of the integral of a stopped process: to bound the integral of `X (a ∧ τ)` by the one
of `X (b ∧ τ)`, up to a constant, for two times `a` and `b` among `t` and `t + 1`, compare `X a`
and `X b` on the event `t < τ`. -/
lemma lintegral_apply_min_le_add {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : ℕ → Ω → ℝ≥0∞} {τ : Ω → ℕ} {t a b : ℕ} (hτ : NullMeasurableSet {ω | t < τ ω} P)
    (ha : a ∈ Icc t (t + 1)) (hb : b ∈ Icc t (t + 1)) {c : ℝ≥0∞}
    (h : ∫⁻ ω in {ω | t < τ ω}, X a ω ∂P ≤ ∫⁻ ω in {ω | t < τ ω}, X b ω ∂P + c) :
    ∫⁻ ω, X (min a (τ ω)) ω ∂P ≤ ∫⁻ ω, X (min b (τ ω)) ω ∂P + c := by
  have h_split {a : ℕ} (ha : a ∈ Icc t (t + 1)) : ∫⁻ ω, X (min a (τ ω)) ω ∂P =
      ∫⁻ ω in {ω | t < τ ω}, X a ω ∂P + ∫⁻ ω in {ω | t < τ ω}ᶜ, X (τ ω) ω ∂P := by
    rw [← lintegral_add_compl₀ _ hτ]
    congr 1
    · refine lintegral_congr_ae ((ae_restrict_iff'₀ hτ).2 (ae_of_all _ fun ω hω ↦ ?_))
      simp only [min_eq_left (ha.2.trans hω)]
    · refine lintegral_congr_ae ((ae_restrict_iff'₀ hτ.compl).2 (ae_of_all _ fun ω hω ↦ ?_))
      simp only [min_eq_right ((not_lt.1 hω).trans ha.1)]
  rw [h_split ha, h_split hb, add_right_comm]
  gcongr

variable {Y : Type*} [MeasurableSpace Y] {K : (t : ℕ) → (Fin t → Y) → Set (ProbabilityMeasure Y)}

/-- **Bounded optional sampling** for the one-step inequalities: a process `G` with
`T_t G_{t+1} ≤ G_t` at every history has robust stopped value at most its time-zero value `G_0`
[KF26, §4.1]. -/
lemma robustStoppedValue_le_of_upperExp_le [MeasurableSpace.CountablyGenerated Y]
    {G : (t : ℕ) → (Fin t → Y) → ℝ≥0∞} (hG : ∀ t, UniversallyMeasurable (G t))
    (h : ∀ t s, upperExp K t (G (t + 1)) s ≤ G t s) : robustStoppedValue K G ≤ G 0 ![] := by
  refine robustStoppedValue_le_iff.2 fun κ hκ P hP τ hτ ↦ ?_
  have := hP.isProbabilityMeasure
  obtain ⟨N, hN⟩ := hτ.1
  let X : ℕ → (ℕ → Y) → ℝ≥0∞ := fun t ω ↦ G t (history t ω)
  have h_anti : Antitone fun t ↦ ∫⁻ ω, X (min t (τ ω)) ω ∂P := by
    refine antitone_nat_of_succ_le fun t ↦ ?_
    obtain ⟨A, hA, hτA⟩ := hτ.exists_setOf_lt_eq t
    rw [← add_zero (∫⁻ ω, X (min t (τ ω)) ω ∂P)]
    refine lintegral_apply_min_le_add (t := t) (a := t + 1) (b := t) ?_ (by simp) (by simp) ?_
    · rw [hτA]
      exact (hA.preimage (measurable_history t).universallyMeasurable).nullMeasurableSet P
    · rw [hτA, add_zero]
      exact hP.setLIntegral_history_succ_le hκ (hG (t + 1)) (h t) hA
  calc ∫⁻ ω, X (τ ω) ω ∂P = ∫⁻ ω, X (min N (τ ω)) ω ∂P := by simp only [min_eq_right (hN _)]
    _ ≤ ∫⁻ ω, X (min 0 (τ ω)) ω ∂P := h_anti (Nat.zero_le N)
    _ = G 0 ![] := by
        have h0 (ω : ℕ → Y) : history 0 ω = ![] := Subsingleton.elim _ _
        simp [X, h0]

end OptionalStopping

/-- The robust stopped value is monotone in the process. -/
lemma robustStoppedValue_mono {Y : Type*} [MeasurableSpace Y]
    {K : (t : ℕ) → (Fin t → Y) → Set (ProbabilityMeasure Y)} {E F : (t : ℕ) → (Fin t → Y) → ℝ≥0∞}
    (hEF : ∀ t s, E t s ≤ F t s) : robustStoppedValue K E ≤ robustStoppedValue K F :=
  robustStoppedValue_le_iff.2 fun _ hκ _ hP _ hτ ↦
    (lintegral_mono fun _ ↦ hEF _ _).trans (le_robustStoppedValue hκ hP hτ)

/-- The time-zero value of a process is at most its robust stopped value, for an analytic local
model: some selection has a path law, and the time `0` is a stopping time. -/
lemma apply_zero_le_robustStoppedValue {Y : Type*} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {K : (t : ℕ) → (Fin t → Y) → Set (ProbabilityMeasure Y)}
    (hK : IsAnalyticLocalModel K) (E : (t : ℕ) → (Fin t → Y) → ℝ≥0∞) :
    E 0 ![] ≤ robustStoppedValue K E := by
  choose κ hκ hκK _ using fun t ↦ exists_universallyMeasurable_upperExp_sub_le hK (t := t)
    (upperSemiAnalytic_const (α := Fin (t + 1) → Y) (0 : ℝ≥0∞)) one_ne_zero
  obtain ⟨P, hP⟩ := exists_isPathLaw hκ
  have := hP.isProbabilityMeasure
  have h0 (ω : ℕ → Y) : history 0 ω = ![] := Subsingleton.elim _ _
  simpa [h0] using le_robustStoppedValue (E := E) (fun t ↦ ⟨hκ t, hκK t⟩) hP
    (isBoundedUnivStoppingTime_const 0)

end Khurana2026Test
