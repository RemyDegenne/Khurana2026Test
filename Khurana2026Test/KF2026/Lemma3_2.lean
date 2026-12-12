/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Khurana2026Test.KF2026.Defs
public import Khurana2026Test.ForLMLExplore.MeasureTheory.Constructions.Polish.SemiAnalytic

/-!
# Lemma 3.2: analytic dynamic-programming facts

For an analytic local model `K` and an upper semianalytic `f`, the one-step upper expectation
`T_t f` is upper semianalytic, `T_t` is monotone and continuous along increasing sequences of upper
semianalytic functions, and, when `f` is bounded, for every `δ > 0` a universally measurable
selection of `K` comes within `δ` of `T_t f` at every history [KF26, Lemma 3.2].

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

/-- **Analytic dynamic-programming facts** [KF26, Lemma 3.2]. -/
theorem lemma_3_2 (hK : IsAnalyticLocalModel K) {t : ℕ} {f : (Fin (t + 1) → Y) → ℝ≥0∞}
    (hf : UpperSemiAnalytic f) :
    UpperSemiAnalytic (upperExp K t f) ∧
      (∀ g : (Fin (t + 1) → Y) → ℝ≥0∞, f ≤ g → upperExp K t f ≤ upperExp K t g) ∧
      (∀ fn : ℕ → (Fin (t + 1) → Y) → ℝ≥0∞, (∀ n, UpperSemiAnalytic (fn n)) → Monotone fn →
        (∀ x, ⨆ n, fn n x = f x) → ∀ s, ⨆ n, upperExp K t (fn n) s = upperExp K t f s) ∧
      ((∃ L, L ≠ ⊤ ∧ ∀ x, f x ≤ L) → ∀ δ : ℝ≥0∞, 0 < δ →
        ∃ κ : (Fin t → Y) → ProbabilityMeasure Y, UniversallyMeasurable κ ∧
          (∀ s, κ s ∈ K t s) ∧
          ∀ s, upperExp K t f s - δ ≤
            ∫⁻ y, f (Fin.snoc (α := fun _ ↦ Y) s y) ∂(κ s).toMeasure) := by
  sorry

end Khurana2026Test
