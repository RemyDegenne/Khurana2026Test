/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Khurana2026Test.KF2026.Proposition4_3
public import LMLExplore.EValues.EProcess.Basic
public import LMLExplore.Probability.Martingale.TestSupermartingale
public import LMLExplore.Probability.Process.Filtration

/-!
# Theorem 5.1: test supermartingales are complete

For an analytic local model `K`, composite test supermartingales form a complete class for the
locally defined sequential hypothesis `P_K` [KF26, Definition 2.7]: every e-process for `P_K` is
dominated, on every path and at every time, by a test supermartingale for `P_K`. More precisely,
an e-process given by Borel functions of the history is dominated at every history by a Borel
process `G` with `G_0 ≤ 1` and `sup_{Q ∈ K(s)} ∫ G_{t+1}(s ⊕ y) dQ(y) ≤ G_t(s)` at every history
`s`, which is a test supermartingale for `P_K` [KF26, Theorem 5.1]. The e-processes are
LMLExplore's `IsEProcess`, valid at the bounded stopping times, which the paper's e-processes are.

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

/-- **Test supermartingales are complete for locally defined sequential hypotheses**
[KF26, Theorem 5.1]. -/
theorem theorem_5_1 (hK : IsAnalyticLocalModel K) :
    (∀ E : ℕ → (ℕ → Y) → ℝ≥0∞, IsEProcess E Filtration.piLT (localNull K) →
      ∃ M : ℕ → (ℕ → Y) → ℝ≥0∞, IsTestSupermartingale M Filtration.piLT (localNull K) ∧
        ∀ t ω, E t ω ≤ M t ω) ∧
    ∀ E : (t : ℕ) → (Fin t → Y) → ℝ≥0∞,
      IsEProcess (fun t ω ↦ E t (history t ω)) Filtration.piLT (localNull K) →
    ∃ G : (t : ℕ) → (Fin t → Y) → ℝ≥0∞, (∀ t, Measurable (G t)) ∧ G 0 ![] ≤ 1 ∧
      (∀ t s, E t s ≤ G t s) ∧ (∀ t s, upperExp K t (G (t + 1)) s ≤ G t s) ∧
      IsTestSupermartingale (fun t ω ↦ G t (history t ω)) Filtration.piLT (localNull K) := by
  refine ⟨fun E hE ↦ ?_, fun E hE ↦ proposition_4_3 hK hE⟩
  -- an adapted process is given by measurable functions of the histories
  have h_ex (t : ℕ) : ∃ f : (Fin t → Y) → ℝ≥0∞, Measurable f ∧ E t = f ∘ history t := by
    have h := hE.adapted t
    rw [piLT_eq_comap_history] at h
    exact h.exists_eq_measurable_comp
  choose f _ hEf using h_ex
  obtain rfl : E = fun t ω ↦ f t (history t ω) := funext hEf
  obtain ⟨G, -, -, hfG, -, hG⟩ := proposition_4_3 hK hE
  exact ⟨_, hG, fun t ω ↦ hfG t (history t ω)⟩

end Khurana2026Test
