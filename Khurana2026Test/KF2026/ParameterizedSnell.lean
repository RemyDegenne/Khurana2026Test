/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Khurana2026Test.KF2026.Theorem3_4

/-!
# The robust stopped value of a parameterized process

Let the process `F t (z, ·)` depend on a parameter `z` of a Polish space `Z`, with `F t` upper
semianalytic jointly in the parameter and the history. The robust stopped value of the process is an
upper semianalytic function of `z`: it is the time-zero value of the robust Snell envelope, and the
recursion that defines the envelope preserves joint upper semianalyticity. For the section lengths
of an analytic set with a parameter, this is the upper semianalyticity of `z ↦ C(D_z)`
[KF26, Lemma D.3].

## Main statements

* `upperSemiAnalytic_sectionLength_prodMk`: the section lengths of an analytic set with a parameter
  are jointly upper semianalytic [KF26, Lemma D.2].
* `upperSemiAnalytic_robustStoppedValue`, `upperSemiAnalytic_robustStoppedValue_sectionLength`: the
  robust stopped value is an upper semianalytic function of the parameter [KF26, Lemma D.3].

## Implementation notes

The paper truncates the section lengths to `[0, m]`, to have bounded processes. The truncation is
not needed here: Lemma C.3 of [KF26] holds for functions with values in `[0, ∞]`, and
Proposition 3.3 of [KF26] for unbounded processes.

## References

* [KF26] D. Khurana and R. Frongillo, *Test supermartingales are complete for locally defined
  sequential hypotheses*, version of August 30, 2026.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Khurana2026Test

variable {Y Z : Type*} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [TopologicalSpace Z] [PolishSpace Z] {K : (t : ℕ) → (Fin t → Y) → Set (ProbabilityMeasure Y)}

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- The section lengths of an analytic set with a parameter are upper semianalytic, jointly in the
parameter and the history [KF26, Lemma D.2]. -/
lemma upperSemiAnalytic_sectionLength_prodMk
    {D : (t : ℕ) → Set (Z × ((Fin t → Y) × ℝ))} (hD : ∀ t, AnalyticSet (D t)) (t : ℕ) :
    UpperSemiAnalytic fun p : Z × (Fin t → Y) ↦
      sectionLength (fun t ↦ Prod.mk p.1 ⁻¹' D t) t p.2 :=
  ((hD t).preimage (f := fun q : (Z × (Fin t → Y)) × ℝ ↦ (q.1.1, (q.1.2, q.2)))
    (by fun_prop)).upperSemiAnalytic_measure_prodMk_left_sfinite volume

/-- The one-step upper expectation preserves joint upper semianalyticity in a parameter and the
history. -/
lemma upperSemiAnalytic_upperExp_prodMk (hK : IsAnalyticLocalModel K) {t : ℕ}
    {f : Z × (Fin (t + 1) → Y) → ℝ≥0∞} (hf : UpperSemiAnalytic f) :
    UpperSemiAnalytic fun p : Z × (Fin t → Y) ↦ upperExp K t (fun s ↦ f (p.1, s)) p.2 := by
  have h : Continuous fun q : (Z × (Fin t → Y)) × Y ↦
      (q.1.1, Fin.snoc (α := fun _ ↦ Y) q.1.2 q.2) :=
    continuous_fst.fst.prodMk
      (Continuous.finSnoc (A := fun _ ↦ Y) continuous_fst.snd continuous_snd)
  have hG : AnalyticSet {q : (Z × (Fin t → Y)) × ProbabilityMeasure Y |
      (q.1.2, q.2) ∈ localGraph K t} :=
    (hK t).2.preimage (by fun_prop)
  exact (hf.comp_continuous h).lintegral_probabilityMeasure.iSup_prodMk_mem hG

/-- **The robust stopped value of a parameterized process** is an upper semianalytic function of the
parameter, for a process that is upper semianalytic jointly in the parameter and the history
[KF26, proof of Lemma D.3]. -/
lemma upperSemiAnalytic_robustStoppedValue (hK : IsAnalyticLocalModel K)
    {F : (t : ℕ) → Z × (Fin t → Y) → ℝ≥0∞} (hF : ∀ t, UpperSemiAnalytic (F t)) :
    UpperSemiAnalytic fun z ↦ robustStoppedValue K fun t s ↦ F t (z, s) := by
  -- the recursion of the Snell envelope preserves joint upper semianalyticity
  have h_aux (k t : ℕ) : UpperSemiAnalytic fun p : Z × (Fin t → Y) ↦
      snellAux K (fun t s ↦ F t (p.1, s)) k t p.2 := by
    induction k generalizing t with
    | zero => exact hF t
    | succ k ih => exact (hF t).sup (upperSemiAnalytic_upperExp_prodMk hK (ih (t + 1)))
  have h_snell (z : Z) : robustStoppedValue K (fun t s ↦ F t (z, s)) =
      ⨆ N, snellAux K (fun t s ↦ F t (z, s)) N 0 ![] :=
    (snell_zero_eq_robustStoppedValue hK
      fun t ↦ (hF t).comp_continuous (Continuous.prodMk_right z)).symm
  simp_rw [h_snell]
  exact .iSup fun N ↦ (h_aux N 0).comp_continuous (g := fun z ↦ (z, ![]))
    (Continuous.prodMk_left _)

/-- For an analytic set `D` with a parameter `z`, the robust stopped-value cost `C(D_z)` of its
sections is an upper semianalytic function of `z` [KF26, Lemma D.3]. -/
lemma upperSemiAnalytic_robustStoppedValue_sectionLength (hK : IsAnalyticLocalModel K)
    {D : (t : ℕ) → Set (Z × ((Fin t → Y) × ℝ))} (hD : ∀ t, AnalyticSet (D t)) :
    UpperSemiAnalytic fun z ↦
      robustStoppedValue K (sectionLength fun t ↦ Prod.mk z ⁻¹' D t) :=
  upperSemiAnalytic_robustStoppedValue hK (upperSemiAnalytic_sectionLength_prodMk hD)

end Khurana2026Test
