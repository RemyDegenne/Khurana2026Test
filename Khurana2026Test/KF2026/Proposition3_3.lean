/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Khurana2026Test.KF2026.Snell

/-!
# Proposition 3.3: the finite-horizon initial-value bound

If an upper semianalytic process `E` has robust stopped value at most `c` at the bounded universally
measurable stopping times, then its finite-horizon robust Snell envelopes have time-zero value at
most `c` [KF26, Proposition 3.3]. The paper states it first for `c = 1`.

For a bounded process, the selections of Lemma 3.2 of [KF26] that come within `δ` of the one-step
upper expectations, and the first time at which the envelope meets the process, lose at most `δ` at
each step. A general process is the supremum of its truncations.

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

/-- The finite-horizon initial-value bound for a bounded process: the first step of the proof of
[KF26, Proposition 3.3]. -/
lemma finiteSnell_zero_le_of_le_const (hK : IsAnalyticLocalModel K)
    {E : (t : ℕ) → (Fin t → Y) → ℝ≥0∞} (hE : ∀ t, UpperSemiAnalytic (E t)) {L : ℝ≥0∞} (hL : L ≠ ∞)
    (hEL : ∀ t s, E t s ≤ L) (N : ℕ) :
    finiteSnell K E N 0 ![] ≤ robustStoppedValue K E := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let M : (t : ℕ) → (Fin t → Y) → ℝ≥0∞ := finiteSnell K E N
  have hM (t : ℕ) : UpperSemiAnalytic (M t) := upperSemiAnalytic_finiteSnell hK hE N t
  -- selections that lose at most `δ` at each step
  let δ : ℝ≥0∞ := ε / N
  have hδ : δ ≠ 0 := ENNReal.div_ne_zero.2 ⟨by simpa using hε.ne', by simp⟩
  choose κ hκ hκK hκδ using fun t ↦
    exists_universallyMeasurable_upperExp_sub_le hK (hM (t + 1)) hδ
  obtain ⟨P, hP⟩ := exists_isPathLaw hκ
  have := hP.isProbabilityMeasure
  -- the first time at which the envelope meets the process
  let τ : (ℕ → Y) → ℕ := firstContact M E N
  have hτ : IsBoundedUnivStoppingTime τ := isBoundedUnivStoppingTime_firstContact
    (fun t _ ↦ (hM t).universallyMeasurable) fun t _ ↦ (hE t).universallyMeasurable
  let X : ℕ → (ℕ → Y) → ℝ≥0∞ := fun t ω ↦ M t (history t ω)
  have h_step (t : ℕ) :
      ∫⁻ ω, X (min t (τ ω)) ω ∂P ≤ ∫⁻ ω, X (min (t + 1) (τ ω)) ω ∂P + δ := by
    obtain ⟨A, hA, hτA⟩ := hτ.exists_setOf_lt_eq t
    have hA' : NullMeasurableSet (history t ⁻¹' A) P :=
      (hA.preimage (measurable_history t).universallyMeasurable).nullMeasurableSet P
    refine lintegral_apply_min_le_add (t := t) (a := t) (b := t + 1) (hτA ▸ hA') (by simp)
      (by simp) ?_
    -- before the contact, the envelope is the one-step upper expectation of the next one
    have h_le (ω : ℕ → Y) (hω : ω ∈ history t ⁻¹' A) : X t ω ≤
        ∫⁻ y, M (t + 1) (Fin.snoc (α := fun _ ↦ Y) (history t ω) y)
          ∂(κ t (history t ω)).toMeasure + δ := by
      have hω' : t < τ ω := by rwa [← hτA] at hω
      have h_max := finiteSnell_of_lt (K := K) (E := E) (hω'.trans_le (firstContact_le ω))
        (history t ω)
      have h_ne : M t (history t ω) ≠ E t (history t ω) := apply_ne_of_lt_firstContact hω'
      have h_eq : X t ω = upperExp K t (M (t + 1)) (history t ω) :=
        h_max.trans ((max_choice _ _).resolve_left fun h ↦ h_ne (h_max.trans h))
      rw [h_eq, ← tsub_le_iff_right]
      refine hκδ t _ (h_eq ▸ ne_top_of_le_ne_top hL ?_)
      exact finiteSnell_le_const hEL N t _
    rw [hτA]
    calc ∫⁻ ω in history t ⁻¹' A, X t ω ∂P
        ≤ ∫⁻ ω in history t ⁻¹' A, (∫⁻ y, M (t + 1) (Fin.snoc (α := fun _ ↦ Y) (history t ω) y)
            ∂(κ t (history t ω)).toMeasure + δ) ∂P :=
          lintegral_mono_ae ((ae_restrict_iff'₀ hA').2 (ae_of_all _ h_le))
      _ = ∫⁻ ω in history t ⁻¹' A, X (t + 1) ω ∂P + δ * P (history t ⁻¹' A) := by
          rw [lintegral_add_right _ measurable_const, setLIntegral_const,
            ← hP.setLIntegral_history_succ (hκ t) (hM (t + 1)).universallyMeasurable hA]
      _ ≤ ∫⁻ ω in history t ⁻¹' A, X (t + 1) ω ∂P + δ := by
          gcongr
          exact mul_le_of_le_one_right' prob_le_one
  have h_iter (n : ℕ) : ∫⁻ ω, X (min 0 (τ ω)) ω ∂P ≤ ∫⁻ ω, X (min n (τ ω)) ω ∂P + n * δ := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans ((add_le_add_left (h_step n) _).trans ?_)
      rw [add_assoc, Nat.cast_add_one, add_mul, one_mul, add_comm δ]
  calc finiteSnell K E N 0 ![] = ∫⁻ ω, X (min 0 (τ ω)) ω ∂P := by
        have h0 (ω : ℕ → Y) : history 0 ω = ![] := Subsingleton.elim _ _
        simp [X, M, h0]
    _ ≤ ∫⁻ ω, X (min N (τ ω)) ω ∂P + N * δ := h_iter N
    _ = ∫⁻ ω, E (τ ω) (history (τ ω) ω) ∂P + N * δ := by
        congr 1
        refine lintegral_congr fun ω ↦ ?_
        simp only [min_eq_right (firstContact_le (M := M) (E := E) (N := N) ω), τ, X]
        exact apply_firstContact_eq (finiteSnell_of_le le_rfl) ω
    _ ≤ robustStoppedValue K E + ε :=
        add_le_add (le_robustStoppedValue (fun t ↦ ⟨hκ t, hκK t⟩) hP hτ) ENNReal.mul_div_le

/-- **The finite-horizon initial-value bound** [KF26, Proposition 3.3]. -/
theorem proposition_3_3 (hK : IsAnalyticLocalModel K) {E : (t : ℕ) → (Fin t → Y) → ℝ≥0∞}
    (hE : ∀ t, UpperSemiAnalytic (E t)) {c : ℝ≥0∞} (hc : robustStoppedValue K E ≤ c) (N : ℕ) :
    finiteSnell K E N 0 ![] ≤ c := by
  -- the truncations `min (E t s) m` increase to `E t s`
  have h_usa (m t : ℕ) : UpperSemiAnalytic fun s ↦ min (E t s) m :=
    (hE t).inf (upperSemiAnalytic_const (m : ℝ≥0∞))
  have h_sup : (fun t s ↦ ⨆ m : ℕ, min (E t s) (m : ℝ≥0∞)) = E := by
    ext t s
    rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
  have h := iSup_finiteSnell hK h_usa
    (fun t s m n hmn ↦ min_le_min le_rfl (Nat.cast_le.2 hmn)) N 0 ![]
  rw [h_sup] at h
  rw [← h]
  refine iSup_le fun m ↦ le_trans ?_ hc
  refine (finiteSnell_zero_le_of_le_const hK (h_usa m) (ENNReal.natCast_ne_top m)
    (fun _ _ ↦ min_le_right _ _) N).trans ?_
  exact robustStoppedValue_mono fun t s ↦ min_le_left _ _

end Khurana2026Test
