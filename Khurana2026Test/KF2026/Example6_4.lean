/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Khurana2026Test.KF2026.Defs
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

/-!
# Example 6.4: a conditional Wasserstein ball

On a compact metric space, the local set of the conditional Wasserstein model is the ball of radius
`ρ` around a nominal law `P₀` for the `1`-Wasserstein distance, Tau Ceti's
`TauCeti.wassersteinEDist 1` [KF26, Example 6.4]. On an uncountable space with `ρ > 0`, the ball is
nonempty and compact, the graph of the constant correspondence is Borel, the ball is not locally
dominated, and for every `1`-Lipschitz `f` and `λ ∈ [0, 1 / (D + ρ)]`, with `D` the diameter, the
factor `1 + λ (f(y) - E_{P₀}[f] - ρ)` is nonnegative with mean at most `1` under every law of the
ball (`example_6_4`). On `[0, 1]`, a ball of small radius around a law with density bounded below
on an interval is not a finite-feature null (`example_6_4_interval`, [KF26, Appendix E.3]), while
a ball around a point mass is one, by [KF26, (9)] (`example_6_4_dirac`). The paper takes
`ρ < D`, which the claims do not use, and notes that the ball is convex.

## References

* [KF26] D. Khurana and R. Frongillo, *Test supermartingales are complete for locally defined
  sequential hypotheses*, version of August 30, 2026.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Khurana2026Test

/-- The ball of radius `ρ` around `P₀` for the `1`-Wasserstein distance [KF26, Example 6.4]. -/
noncomputable def wassersteinBall {Y : Type*} [MeasurableSpace Y] [EDist Y] (P₀ : Measure Y)
    (ρ : ℝ) : Set (ProbabilityMeasure Y) :=
  {Q | TauCeti.wassersteinEDist 1 Q.toMeasure P₀ ≤ ENNReal.ofReal ρ}

/-- **A conditional Wasserstein ball** [KF26, Example 6.4]: regularity, nondomination and the
Kantorovich–Rubinstein betting factors. -/
theorem example_6_4 {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [Uncountable Y] (P₀ : ProbabilityMeasure Y) {ρ : ℝ} (hρ : 0 < ρ) :
    (wassersteinBall P₀.toMeasure ρ).Nonempty ∧ IsCompact (wassersteinBall P₀.toMeasure ρ) ∧
      (∀ t, MeasurableSet (localGraph (fun _ _ ↦ wassersteinBall P₀.toMeasure ρ) t)) ∧
      ¬ IsLocallyDominated (wassersteinBall P₀.toMeasure ρ) ∧
      ∀ f : Y → ℝ, LipschitzWith 1 f → ∀ l ∈ Icc 0 (Metric.diam (univ : Set Y) + ρ)⁻¹,
        (∀ y, 0 ≤ 1 + l * (f y - ∫ x, f x ∂P₀.toMeasure - ρ)) ∧
        ∀ Q ∈ wassersteinBall P₀.toMeasure ρ,
          ∫ y, (1 + l * (f y - ∫ x, f x ∂P₀.toMeasure - ρ)) ∂Q.toMeasure ≤ 1 := by
  sorry

/-- **A small Wasserstein ball around a diffuse law is not a finite-feature null**
[KF26, Example 6.4], proved in [KF26, Appendix E.3]: on `[0, 1]`, if `P₀ ≥ c · Leb` on `[a, b]`
and `0 < ρ < c (b - a)² / 16`, the ball of radius `ρ` around `P₀` is not a finite-feature null. -/
theorem example_6_4_interval (P₀ : ProbabilityMeasure unitInterval) {a b c ρ : ℝ} (hab : a < b)
    (hP₀ : ∀ A : Set ℝ, MeasurableSet A → A ⊆ Icc a b →
      ENNReal.ofReal c * volume A ≤ P₀.toMeasure.map ((↑) : unitInterval → ℝ) A)
    (hρ : 0 < ρ) (hρc : ρ < c * (b - a) ^ 2 / 16) :
    ¬ IsFiniteFeatureNull (wassersteinBall P₀.toMeasure ρ) := by
  sorry

/-- **A Wasserstein ball around a point mass is a single expectation constraint**
[KF26, Example 6.4, (9)]: on a compact metric space, `W₁(Q, δ_{y₀}) = E_Q[d(Y, y₀)]`, so the ball is
a finite-feature null. -/
theorem example_6_4_dirac {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (y₀ : Y) (ρ : ℝ) :
    IsFiniteFeatureNull (wassersteinBall (Measure.dirac y₀) ρ) := by
  sorry

end Khurana2026Test
