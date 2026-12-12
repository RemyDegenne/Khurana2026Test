/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Khurana2026Test.KF2026.Defs
public import Khurana2026Test.ForLMLExplore.MeasureTheory.Constructions.Polish.SemiAnalytic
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

/-- **The alternating Snell–reflection construction** [KF26, Proposition 4.3]. -/
theorem proposition_4_3 (hK : IsAnalyticLocalModel K) {E : (t : ℕ) → (Fin t → Y) → ℝ≥0∞}
    (hE : IsEProcess (fun t ω ↦ E t (history t ω)) Filtration.piLT (localNull K)) :
    ∃ G : (t : ℕ) → (Fin t → Y) → ℝ≥0∞, (∀ t, Measurable (G t)) ∧ G 0 ![] ≤ 1 ∧
      (∀ t s, E t s ≤ G t s) ∧ (∀ t s, upperExp K t (G (t + 1)) s ≤ G t s) ∧
      IsTestSupermartingale (fun t ω ↦ G t (history t ω)) Filtration.piLT (localNull K) := by
  sorry

end Khurana2026Test
