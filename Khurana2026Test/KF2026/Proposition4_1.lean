/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Khurana2026Test.KF2026.Defs
public import Khurana2026Test.ForLMLExplore.MeasureTheory.Constructions.Polish.SemiAnalytic

/-!
# Proposition 4.1: a Borel hull with the same stopped-value cost

An analytic family of sets `D t` of pairs of a history and a real is contained in a Borel family
`B t` with the same robust stopped-value cost `C(B) = C(D)`, the robust stopped value of the section
lengths [KF26, Proposition 4.1]. The paper takes `D ⊆ H × [0, ∞)` and assumes `C(D) < ∞`; the
statement takes the sections in `ℝ`, and `C(D) = ∞` is allowed, with `B` the whole space.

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

/-- **A Borel hull preserving the stopped-value cost** [KF26, Proposition 4.1]. -/
theorem proposition_4_1 (hK : IsAnalyticLocalModel K) {D : (t : ℕ) → Set ((Fin t → Y) × ℝ)}
    (hD : ∀ t, AnalyticSet (D t)) :
    ∃ B : (t : ℕ) → Set ((Fin t → Y) × ℝ), (∀ t, MeasurableSet (B t)) ∧ (∀ t, D t ⊆ B t) ∧
      robustStoppedValue K (sectionLength B) = robustStoppedValue K (sectionLength D) := by
  sorry

end Khurana2026Test
