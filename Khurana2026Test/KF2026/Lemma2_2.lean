/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Khurana2026Test.KF2026.PathLaw

/-!
# Lemma 2.2: the path law of a selection

A family of universally measurable one-step laws `κ t : (Fin t → Y) → ∆(Y)` on a standard Borel
space determines a unique path law `P^κ`: a probability measure on the paths under which `κ t` is
the conditional law of the next observation given the history of length `t` [KF26, Lemma 2.2]. The
paper states it for `K`-selections; the statement holds for every universally measurable family. The
iterated-integral formula, which the paper states first, is `IsPathLaw.lintegral_history`.

## References

* [KF26] D. Khurana and R. Frongillo, *Test supermartingales are complete for locally defined
  sequential hypotheses*, version of August 30, 2026.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace Khurana2026Test

variable {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y]

/-- **The path law induced by a selection** [KF26, Lemma 2.2]: a universally measurable family of
one-step laws has a unique path law. -/
theorem lemma_2_2 {κ : (t : ℕ) → (Fin t → Y) → ProbabilityMeasure Y}
    (hκ : ∀ t, UniversallyMeasurable (κ t)) :
    ∃! P : Measure (ℕ → Y), IsPathLaw κ P := by
  obtain ⟨P, hP⟩ := exists_isPathLaw hκ
  exact ⟨P, hP, fun P' hP' ↦ hP'.eq hP hκ⟩

end Khurana2026Test
