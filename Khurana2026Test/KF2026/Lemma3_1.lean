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
import Khurana2026Test.KF2026.StoppingTime
import LMLExplore.Probability.Process.StoppedValue

/-!
# Lemma 3.1: Borel e-processes are bounded-stopping valid

An e-process for `P_K`, whose values are Borel functions of the history, has robust stopped value
at most `1` at the bounded universally measurable stopping times [KF26, Lemma 3.1]. The e-process is
LMLExplore's `IsEProcess`, valid at the bounded stopping times of the filtration of the past, which
the paper's e-processes are. The paper's bounded-stopping validity also asks `E_0 ≤ 1`, which holds
when `P_K` is nonempty.

## References

* [KF26] D. Khurana and R. Frongillo, *Test supermartingales are complete for locally defined
  sequential hypotheses*, version of August 30, 2026.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Khurana2026Test

variable {Y : Type*} [MeasurableSpace Y] {K : (t : ℕ) → (Fin t → Y) → Set (ProbabilityMeasure Y)}

/-- **Borel composite e-processes are bounded-stopping valid** [KF26, Lemma 3.1]. -/
theorem lemma_3_1 {E : (t : ℕ) → (Fin t → Y) → ℝ≥0∞}
    (hE : IsEProcess (fun t ω ↦ E t (history t ω)) Filtration.piLT (localNull K)) :
    robustStoppedValue K E ≤ 1 := by
  refine robustStoppedValue_le_iff.2 fun κ hκ P hP τ hτ ↦ ?_
  have := hP.isProbabilityMeasure
  obtain ⟨σ, hσ, -, hστ⟩ := hτ.exists_isStoppingTime_ae_eq P
  calc ∫⁻ ω, E (τ ω) (history (τ ω) ω) ∂P
      = ∫⁻ ω, stoppedValue (fun t ω ↦ E t (history t ω)) (fun ω ↦ (σ ω : WithTop ℕ)) ω ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [hστ] with ω hω
        simp only [stoppedValue_natCast]
        rw [hω]
    _ ≤ 1 := hE.lintegral_le_one hσ (fun _ ↦ WithTop.coe_ne_top) ⟨κ, hκ, hP⟩

end Khurana2026Test
