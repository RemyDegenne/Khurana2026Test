/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Khurana2026Test.ForLMLExplore.MeasureTheory.Measure.ProbabilityMeasure.CountablyGenerated
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Measure.WithDensityFinite

/-!
# Universally measurable sets and functions

A set is **universally measurable** if it is null measurable for every probability measure, that
is, if it belongs to the completion of the σ-algebra for every probability measure
[BS96, Definition 7.18], [Kec95, §21.C]. A function is universally measurable if it is null
measurable for every probability measure: its preimages of measurable sets are universally
measurable.

The universally measurable sets form a σ-algebra, for which the universally measurable functions
are the measurable ones, so that the closure properties of measurable functions apply to them. The
notions do not change with s-finite measures instead of probability measures. Universally measurable
functions compose, while functions that are only Lebesgue measurable do not.

Under one fixed s-finite measure, a universally measurable function with values in a countably
generated space is almost everywhere equal to a measurable one, its **measurable modification**. For
a map into the probability measures this is a Markov kernel, so that the integral of a universally
measurable function against a universally measurable family of probability measures is universally
measurable.

## Main definitions

* `MeasureTheory.UniversallyMeasurableSet s`: `s` is null measurable for every probability measure.
* `MeasureTheory.UniversallyMeasurable f`: `f` is null measurable for every probability measure.
* `MeasureTheory.universallyMeasurableSpace α`: the σ-algebra of the universally measurable sets.

## Main statements

* `MeasurableSet.universallyMeasurableSet`, `Measurable.universallyMeasurable`: measurable sets and
  functions are universally measurable.
* `MeasureTheory.UniversallyMeasurable.universallyMeasurableSet_preimage`,
  `MeasureTheory.UniversallyMeasurableSet.preimage`: the preimage of a measurable set, or of a
  universally measurable set, by a universally measurable function is universally measurable.
* `MeasureTheory.universallyMeasurable_iff_measurable`: the universally measurable functions are the
  measurable functions for the σ-algebra of the universally measurable sets.
* `MeasureTheory.UniversallyMeasurableSet.nullMeasurableSet_of_sFinite`,
  `MeasureTheory.UniversallyMeasurable.nullMeasurable_of_sFinite`: universally measurable sets and
  functions are null measurable for every s-finite measure.
* `MeasureTheory.UniversallyMeasurable.comp`, `MeasureTheory.UniversallyMeasurable.prodMk`,
  `MeasureTheory.UniversallyMeasurable.iSup`, `MeasureTheory.UniversallyMeasurable.indicator`:
  compositions, pairs, countable suprema and indicators of universally measurable functions are
  universally measurable.
* `MeasureTheory.UniversallyMeasurable.aemeasurable`,
  `MeasureTheory.UniversallyMeasurable.exists_kernel_ae_eq`: the measurable modification of a
  universally measurable function, and of a universally measurable kernel [KF26, Lemma A.1].
* `MeasureTheory.UniversallyMeasurable.lintegral_probabilityMeasure`: the integral against a
  universally measurable family of probability measures is universally measurable.

## References

* [BS96] D. P. Bertsekas and S. E. Shreve, *Stochastic Optimal Control: The Discrete-Time Case*,
  Athena Scientific, 1996.
* [Kec95] A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995.
* [KF26] D. Khurana and R. Frongillo, *Test supermartingales are complete for locally defined
  sequential hypotheses*, version of August 30, 2026.
-/

@[expose] public section

open ProbabilityTheory
open scoped ENNReal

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

/-! ### The σ-algebra of the universally measurable sets -/

/-- The σ-algebra of the universally measurable sets of a measurable space [BS96, §7.7]. -/
@[implicit_reducible]
def universallyMeasurableSpace (α : Type*) [MeasurableSpace α] : MeasurableSpace α where
  MeasurableSet' := UniversallyMeasurableSet
  measurableSet_empty := MeasurableSet.empty.universallyMeasurableSet
  measurableSet_compl _ hs := fun μ hμ ↦ (hs μ hμ).compl
  measurableSet_iUnion _ hs := fun μ hμ ↦ .iUnion fun i ↦ hs i μ hμ

/-- The measurable sets of `universallyMeasurableSpace α` are the universally measurable sets. -/
lemma measurableSet_universallyMeasurableSpace_iff :
    MeasurableSet[universallyMeasurableSpace α] s ↔ UniversallyMeasurableSet s :=
  Iff.rfl

/-- A function is universally measurable if and only if it is measurable for the σ-algebra of the
universally measurable sets. -/
lemma universallyMeasurable_iff_measurable :
    UniversallyMeasurable f ↔ Measurable[universallyMeasurableSpace α] f :=
  ⟨fun hf _ ht ↦ hf.universallyMeasurableSet_preimage ht, fun hf μ hμ _ ht ↦ hf ht μ hμ⟩

alias ⟨UniversallyMeasurable.measurable, _⟩ := universallyMeasurable_iff_measurable

/-- The measurable sets are universally measurable. -/
lemma le_universallyMeasurableSpace : ‹MeasurableSpace α› ≤ universallyMeasurableSpace α :=
  fun _ hs ↦ hs.universallyMeasurableSet

namespace UniversallyMeasurableSet

variable {t : Set α}

/-- The complement of a universally measurable set is universally measurable. -/
lemma compl (hs : UniversallyMeasurableSet s) : UniversallyMeasurableSet sᶜ :=
  fun μ hμ ↦ (hs μ hμ).compl

/-- A countable union of universally measurable sets is universally measurable. -/
lemma iUnion {ι : Sort*} [Countable ι] {s : ι → Set α} (hs : ∀ i, UniversallyMeasurableSet (s i)) :
    UniversallyMeasurableSet (⋃ i, s i) :=
  fun μ hμ ↦ .iUnion fun i ↦ hs i μ hμ

/-- A countable intersection of universally measurable sets is universally measurable. -/
lemma iInter {ι : Sort*} [Countable ι] {s : ι → Set α} (hs : ∀ i, UniversallyMeasurableSet (s i)) :
    UniversallyMeasurableSet (⋂ i, s i) :=
  fun μ hμ ↦ .iInter fun i ↦ hs i μ hμ

/-- The union of two universally measurable sets is universally measurable. -/
lemma union (hs : UniversallyMeasurableSet s) (ht : UniversallyMeasurableSet t) :
    UniversallyMeasurableSet (s ∪ t) :=
  fun μ hμ ↦ (hs μ hμ).union (ht μ hμ)

/-- The intersection of two universally measurable sets is universally measurable. -/
lemma inter (hs : UniversallyMeasurableSet s) (ht : UniversallyMeasurableSet t) :
    UniversallyMeasurableSet (s ∩ t) :=
  fun μ hμ ↦ (hs μ hμ).inter (ht μ hμ)

/-- The difference of two universally measurable sets is universally measurable. -/
lemma diff (hs : UniversallyMeasurableSet s) (ht : UniversallyMeasurableSet t) :
    UniversallyMeasurableSet (s \ t) :=
  fun μ hμ ↦ (hs μ hμ).diff (ht μ hμ)

/-- A universally measurable set is null measurable for every s-finite measure. -/
lemma nullMeasurableSet_of_sFinite (hs : UniversallyMeasurableSet s) (μ : Measure α) [SFinite μ] :
    NullMeasurableSet s μ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · exact .of_null (by simp)
  · have : NeZero μ := ⟨hμ⟩
    exact (hs.nullMeasurableSet μ.toFinite).mono_ac (absolutelyContinuous_toFinite μ)

/-- The preimage of a universally measurable set by a universally measurable function is universally
measurable. -/
lemma preimage {s : Set β} (hs : UniversallyMeasurableSet s) (hf : UniversallyMeasurable f) :
    UniversallyMeasurableSet (f ⁻¹' s) := by
  intro μ hμ
  -- for the completion `μ'` of `μ`, `f` is a measurable function `f'`, which has a law
  let μ' : Measure (NullMeasurableSpace α μ) := μ.completion
  let f' : NullMeasurableSpace α μ → β := f
  have hf' : Measurable f' := hf.nullMeasurable μ
  have hμ' : IsProbabilityMeasure μ' := ⟨hμ.measure_univ⟩
  have hν : IsProbabilityMeasure (μ'.map f') :=
    (Measure.isProbabilityMeasure_map_iff hf'.aemeasurable).2 hμ'
  have h : NullMeasurableSet (f' ⁻¹' s) μ' :=
    (hs.nullMeasurableSet (μ'.map f')).preimage (hf'.quasiMeasurePreserving μ')
  exact h.measurable_of_complete

end UniversallyMeasurableSet

namespace UniversallyMeasurable

variable {γ : Type*} [MeasurableSpace γ]

/-- The composition of two universally measurable functions is universally measurable
[BS96, §7.7]. -/
lemma comp {g : β → γ} (hg : UniversallyMeasurable g) (hf : UniversallyMeasurable f) :
    UniversallyMeasurable (g ∘ f) :=
  universallyMeasurable_iff_measurable.2 fun _ ht ↦
    (hg.universallyMeasurableSet_preimage ht).preimage hf

/-- The composition of a universally measurable function with a measurable one is universally
measurable. -/
lemma comp_measurable {g : β → γ} (hg : UniversallyMeasurable g) (hf : Measurable f) :
    UniversallyMeasurable (g ∘ f) :=
  hg.comp hf.universallyMeasurable

/-- The pair of two universally measurable functions is universally measurable. -/
lemma prodMk {g : α → γ} (hf : UniversallyMeasurable f) (hg : UniversallyMeasurable g) :
    UniversallyMeasurable fun x ↦ (f x, g x) :=
  universallyMeasurable_iff_measurable.2 (hf.measurable.prodMk hg.measurable)

/-- A countable supremum of universally measurable functions is universally measurable. -/
lemma iSup {ι : Sort*} [Countable ι] [TopologicalSpace β] [ConditionallyCompleteLinearOrder β]
    [OrderTopology β] [SecondCountableTopology β] [BorelSpace β] {f : ι → α → β}
    (hf : ∀ i, UniversallyMeasurable (f i)) : UniversallyMeasurable fun x ↦ ⨆ i, f i x :=
  universallyMeasurable_iff_measurable.2 (.iSup fun i ↦ (hf i).measurable)

/-- A universally measurable function, set to `0` outside a universally measurable set, is
universally measurable. -/
lemma indicator [Zero β] (hf : UniversallyMeasurable f) (hs : UniversallyMeasurableSet s) :
    UniversallyMeasurable (s.indicator f) :=
  universallyMeasurable_iff_measurable.2 (hf.measurable.indicator hs)

/-- A universally measurable function is null measurable for every s-finite measure. -/
lemma nullMeasurable_of_sFinite (hf : UniversallyMeasurable f) (μ : Measure α) [SFinite μ] :
    NullMeasurable f μ :=
  fun _ ht ↦ (hf.universallyMeasurableSet_preimage ht).nullMeasurableSet_of_sFinite μ

/-- **Measurable modification of a universally measurable function** [KF26, Lemma A.1]: a
universally measurable function with values in a countably generated space is almost everywhere
equal to a measurable one, for every s-finite measure. -/
lemma aemeasurable [MeasurableSpace.CountablyGenerated β] (hf : UniversallyMeasurable f)
    (μ : Measure α) [SFinite μ] : AEMeasurable f μ :=
  (hf.nullMeasurable_of_sFinite μ).aemeasurable

/-- **Measurable modification of a universally measurable kernel** [KF26, Lemma A.1]: for every
s-finite measure `μ`, a universally measurable map into the probability measures on a countably
generated space is `μ`-almost everywhere equal to a Markov kernel. -/
lemma exists_kernel_ae_eq [MeasurableSpace.CountablyGenerated β] {κ : α → ProbabilityMeasure β}
    (hκ : UniversallyMeasurable κ) (μ : Measure α) [SFinite μ] :
    ∃ η : Kernel α β, IsMarkovKernel η ∧ ∀ᵐ x ∂μ, (κ x).toMeasure = η x := by
  have hκ' := hκ.aemeasurable μ
  refine ⟨⟨fun x ↦ (hκ'.mk κ x).toMeasure, measurable_subtypeVal.comp hκ'.measurable_mk⟩,
    ⟨fun x ↦ (hκ'.mk κ x).prop⟩, ?_⟩
  filter_upwards [hκ'.ae_eq_mk] with x hx
  exact congrArg _ hx

/-- The integral of a universally measurable function of two variables, in the second variable and
for a universally measurable family of probability measures, is a universally measurable function
of the first variable [BS96, §7.7]. -/
lemma lintegral_probabilityMeasure [MeasurableSpace.CountablyGenerated β]
    {κ : α → ProbabilityMeasure β} (hκ : UniversallyMeasurable κ) {f : α × β → ℝ≥0∞}
    (hf : UniversallyMeasurable f) :
    UniversallyMeasurable fun x ↦ ∫⁻ y, f (x, y) ∂(κ x).toMeasure := by
  intro μ hμ
  -- a Markov kernel `η` and a measurable `g` that are almost everywhere equal to `κ` and to `f`
  obtain ⟨η, hη, hκη⟩ := hκ.exists_kernel_ae_eq μ
  have hf' := hf.aemeasurable (μ ⊗ₘ η)
  have hfg := Measure.ae_ae_of_ae_compProd hf'.ae_eq_mk
  refine AEMeasurable.nullMeasurable ⟨fun x ↦ ∫⁻ y, hf'.mk f (x, y) ∂η x,
    hf'.measurable_mk.lintegral_kernel_prod_right', ?_⟩
  filter_upwards [hκη, hfg] with x hx hfx
  rw [hx]
  exact lintegral_congr_ae hfx

end UniversallyMeasurable

end MeasureTheory
