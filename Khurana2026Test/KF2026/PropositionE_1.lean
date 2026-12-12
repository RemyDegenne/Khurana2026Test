/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Khurana2026Test.KF2026.Defs

/-!
# Proposition E.1: a nondomination criterion

A set of laws that contains uncountably many laws giving positive mass to pairwise disjoint
measurable sets is not dominated by a σ-finite measure [KF26, Proposition E.1].

## Main statements

* `not_isLocallyDominated_of_uncountable`: the criterion [KF26, Proposition E.1].

## References

* [KF26] D. Khurana and R. Frongillo, *Test supermartingales are complete for locally defined
  sequential hypotheses*, version of August 30, 2026.
-/

@[expose] public section

open MeasureTheory Set

namespace Khurana2026Test

variable {Y : Type*} [MeasurableSpace Y] {K₀ K₁ : Set (ProbabilityMeasure Y)}

/-- A subset of a locally dominated set of laws is locally dominated. -/
lemma IsLocallyDominated.mono (h : IsLocallyDominated K₁) (hK : K₀ ⊆ K₁) :
    IsLocallyDominated K₀ := by
  obtain ⟨ν, hν, hac⟩ := h
  exact ⟨ν, hν, fun Q hQ ↦ hac Q (hK hQ)⟩

/-- **A nondomination criterion** [KF26, Proposition E.1]: if a set of laws contains uncountably
many laws `Q i` with `Q i (B i) ≠ 0` for pairwise disjoint measurable sets `B i`, no σ-finite
measure dominates it. -/
lemma not_isLocallyDominated_of_uncountable {ι : Type*} [Uncountable ι]
    {Q : ι → ProbabilityMeasure Y} (hQ : ∀ i, Q i ∈ K₀) {B : ι → Set Y}
    (hB : ∀ i, MeasurableSet (B i)) (hdisj : Pairwise (Function.onFun Disjoint B))
    (hpos : ∀ i, (Q i).toMeasure (B i) ≠ 0) : ¬ IsLocallyDominated K₀ := by
  rintro ⟨ν, hν, hac⟩
  have hcount := Measure.countable_meas_pos_of_disjoint_iUnion (μ := ν) hB hdisj
  have huniv : {i | 0 < ν (B i)} = univ :=
    eq_univ_of_forall fun i ↦ pos_iff_ne_zero.2 fun h ↦ hpos i (hac _ (hQ i) h)
  rw [huniv] at hcount
  exact not_countable (countable_univ_iff.1 hcount)

end Khurana2026Test
