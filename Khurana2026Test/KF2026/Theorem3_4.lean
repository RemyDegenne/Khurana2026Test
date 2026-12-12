/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Khurana2026Test.KF2026.Defs
public import Khurana2026Test.ForLMLExplore.MeasureTheory.Constructions.Polish.SemiAnalytic

/-!
# Theorem 3.4: upper semianalytic Snell domination

If an upper semianalytic process `E` has robust stopped value at most `c`, its infinite-horizon
robust Snell envelope `M` is upper semianalytic, dominates `E` at every history, has `M_0 ≤ c`,
satisfies the one-step inequalities `T_t M_{t+1} ≤ M_t` at every history, and is a supermartingale
under the path law of every `K`-selection [KF26, Theorem 3.4]. The supermartingale property is
stated on the events `{history t ω ∈ A}` of Borel sets `A` of histories, which generate the
filtration of the past.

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

/-- **Upper semianalytic Snell domination** [KF26, Theorem 3.4]. -/
theorem theorem_3_4 (hK : IsAnalyticLocalModel K) {E : (t : ℕ) → (Fin t → Y) → ℝ≥0∞}
    (hE : ∀ t, UpperSemiAnalytic (E t)) {c : ℝ≥0∞} (hc : robustStoppedValue K E ≤ c) :
    (∀ t, UpperSemiAnalytic (snell K E t)) ∧ (∀ t s, E t s ≤ snell K E t s) ∧
      snell K E 0 ![] ≤ c ∧ (∀ t s, upperExp K t (snell K E (t + 1)) s ≤ snell K E t s) ∧
      ∀ κ, IsSelection K κ → ∀ P, IsPathLaw κ P → ∀ (t : ℕ) (A : Set (Fin t → Y)),
        MeasurableSet A → ∫⁻ ω in history t ⁻¹' A, snell K E (t + 1) (history (t + 1) ω) ∂P ≤
          ∫⁻ ω in history t ⁻¹' A, snell K E t (history t ω) ∂P := by
  sorry

end Khurana2026Test
