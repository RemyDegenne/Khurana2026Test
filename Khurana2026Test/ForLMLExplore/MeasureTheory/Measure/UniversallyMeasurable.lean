/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Universally measurable sets and functions

A set is **universally measurable** if it is null measurable for every probability measure, that
is, if it belongs to the completion of the σ-algebra for every probability measure
[BS96, Definition 7.18], [Kec95, §21.C]. A function is universally measurable if it is null
measurable for every probability measure: its preimages of measurable sets are universally
measurable.

## Main definitions

* `MeasureTheory.UniversallyMeasurableSet s`: `s` is null measurable for every probability measure.
* `MeasureTheory.UniversallyMeasurable f`: `f` is null measurable for every probability measure.

## Main statements

* `MeasurableSet.universallyMeasurableSet`, `Measurable.universallyMeasurable`: measurable sets and
  functions are universally measurable.
* `MeasureTheory.UniversallyMeasurable.universallyMeasurableSet_preimage`: the preimage of a
  measurable set by a universally measurable function is universally measurable.

## References

* [BS96] D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete-Time Case*,
  Athena Scientific, 1996.
* [Kec95] A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995.
-/

@[expose] public section

namespace MeasureTheory

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {s : Set α} {f : α → β}

/-- A set is **universally measurable** if it is null measurable for every probability measure
[BS96, Definition 7.18]. -/
def UniversallyMeasurableSet (s : Set α) : Prop :=
  ∀ μ : Measure α, IsProbabilityMeasure μ → NullMeasurableSet s μ

/-- A function is **universally measurable** if it is null measurable for every probability
measure [BS96, Definition 7.20]. -/
def UniversallyMeasurable (f : α → β) : Prop :=
  ∀ μ : Measure α, IsProbabilityMeasure μ → NullMeasurable f μ

/-- A measurable set is universally measurable. -/
lemma _root_.MeasurableSet.universallyMeasurableSet (hs : MeasurableSet s) :
    UniversallyMeasurableSet s :=
  fun _ _ ↦ hs.nullMeasurableSet

/-- A measurable function is universally measurable. -/
lemma _root_.Measurable.universallyMeasurable (hf : Measurable f) : UniversallyMeasurable f :=
  fun _ _ ↦ hf.nullMeasurable

/-- A universally measurable set is null measurable for every probability measure. -/
lemma UniversallyMeasurableSet.nullMeasurableSet (hs : UniversallyMeasurableSet s)
    (μ : Measure α) [IsProbabilityMeasure μ] : NullMeasurableSet s μ :=
  hs μ inferInstance

/-- A universally measurable function is null measurable for every probability measure. -/
lemma UniversallyMeasurable.nullMeasurable (hf : UniversallyMeasurable f) (μ : Measure α)
    [IsProbabilityMeasure μ] : NullMeasurable f μ :=
  hf μ inferInstance

/-- The preimage of a measurable set by a universally measurable function is universally
measurable. -/
lemma UniversallyMeasurable.universallyMeasurableSet_preimage (hf : UniversallyMeasurable f)
    {t : Set β} (ht : MeasurableSet t) : UniversallyMeasurableSet (f ⁻¹' t) :=
  fun μ hμ ↦ hf μ hμ ht

end MeasureTheory
