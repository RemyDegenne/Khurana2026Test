/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Khurana2026Test.ForLMLExplore.MeasureTheory.Constructions.Polish.TreeRank
import TauCeti.MeasureTheory.Constructions.Polish.Analytic

/-!
# The first reflection theorem

Let `Φ` be a property of the subsets of a Polish space `X`. It is **`Π¹₁` on `Σ¹₁`** if, for each
analytic set `A ⊆ Z × X` with `Z` Polish, the points `z` whose section `A_z` has the property form a
coanalytic set; and `Π¹₁` on `Π¹₁` if the same holds for each coanalytic set `A`. The first
reflection theorem states that a property that is `Π¹₁` on `Π¹₁`, and that holds for a coanalytic
set, holds for a Borel subset of it. In the dual form, a property that is `Π¹₁` on `Σ¹₁`, and that
holds for an analytic set, holds for a Borel superset of it. Lusin's separation theorem is the
dual form for the property of being disjoint from a given analytic set.

The theorem replaces an analytic set by a larger Borel set without losing a property that does not
pass to larger sets in general, such as a bound on a supremum of integrals.

## Main definitions

* `MeasureTheory.CoanalyticOnAnalytic Φ`: the property `Φ` is `Π¹₁` on `Σ¹₁`.
* `MeasureTheory.CoanalyticOnCoanalytic Φ`: the property `Φ` is `Π¹₁` on `Π¹₁`.

## Main statements

* `MeasureTheory.CoanalyticOnAnalytic.analyticSet_not`: the definition tests the families indexed by
  the Baire space `ℕ → ℕ`, and extends to the families indexed by every Polish space.
* `MeasureTheory.exists_measurableSet_superset_of_coanalyticOnAnalytic`: the dual form of the first
  reflection theorem [KF26, Theorem D.1].
* `MeasureTheory.exists_measurableSet_subset_of_coanalyticOnCoanalytic`: the first reflection
  theorem [Kec95, Theorem 35.10].

## Implementation notes

The proof represents the analytic set `D` by a family `F` of trees, such that `x ∈ D` if and only if
`F x` is ill-founded. For a tree `S`, let `A S` be the set of the `x` such that `S` maps to `F x` by
a length-preserving monotone map. It is an analytic condition on a code of `S` and on `x`. If `S` is
ill-founded, `A S = D`. If `S` is well-founded, `A S` is a Borel set that contains `D`. If no Borel
superset of `D` had the property, the well-founded trees would be the trees `S` such that `A S` does
not have it, and their codes would form an analytic set. They do not, since the ranks of an analytic
family of well-founded trees are bounded by a countable ordinal.

## References

* [Kec95] A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995.
* [KF26] D. Khurana and R. Frongillo, *Test supermartingales are complete for locally defined
  sequential hypotheses*, version of August 30, 2026.
-/

public section

open Descriptive Descriptive.Tree Set

namespace MeasureTheory

variable {X Z ι : Type*} [TopologicalSpace X] [TopologicalSpace Z]

/-- A property `Φ` of the subsets of `X` is **coanalytic on analytic sets**, or `Π¹₁` on `Σ¹₁`, if
for each analytic set `A ⊆ (ℕ → ℕ) × X`, the sequences `z` whose section `A_z` has the property form
a coanalytic set. The Baire space can be replaced by every Polish space:
see `CoanalyticOnAnalytic.analyticSet_not`. -/
def CoanalyticOnAnalytic (Φ : Set X → Prop) : Prop :=
  ∀ A : Set ((ℕ → ℕ) × X), AnalyticSet A → AnalyticSet {z | ¬ Φ (Prod.mk z ⁻¹' A)}

/-- A property `Φ` of the subsets of `X` is **coanalytic on coanalytic sets**, or `Π¹₁` on `Π¹₁`, if
for each coanalytic set `A ⊆ (ℕ → ℕ) × X`, the sequences `z` whose section `A_z` has the property
form a coanalytic set. -/
def CoanalyticOnCoanalytic (Φ : Set X → Prop) : Prop :=
  ∀ A : Set ((ℕ → ℕ) × X), AnalyticSet Aᶜ → AnalyticSet {z | ¬ Φ (Prod.mk z ⁻¹' A)}

lemma coanalyticOnAnalytic_def {Φ : Set X → Prop} : CoanalyticOnAnalytic Φ ↔
    ∀ A : Set ((ℕ → ℕ) × X), AnalyticSet A → AnalyticSet {z | ¬ Φ (Prod.mk z ⁻¹' A)} :=
  Iff.rfl

lemma coanalyticOnCoanalytic_def {Φ : Set X → Prop} : CoanalyticOnCoanalytic Φ ↔
    ∀ A : Set ((ℕ → ℕ) × X), AnalyticSet Aᶜ → AnalyticSet {z | ¬ Φ (Prod.mk z ⁻¹' A)} :=
  Iff.rfl

/-- A property is `Π¹₁` on `Π¹₁` if and only if the property of the complements is `Π¹₁` on
`Σ¹₁`. -/
lemma coanalyticOnCoanalytic_iff_compl {Φ : Set X → Prop} :
    CoanalyticOnCoanalytic Φ ↔ CoanalyticOnAnalytic fun s ↦ Φ sᶜ :=
  ⟨fun h A hA ↦ h Aᶜ (by rwa [compl_compl]), fun h A hA ↦ by simpa [preimage_compl] using h Aᶜ hA⟩

/-- A property that is `Π¹₁` on `Σ¹₁` for the families indexed by the Baire space is so for the
families indexed by each Polish space. -/
lemma CoanalyticOnAnalytic.analyticSet_not [PolishSpace X] [PolishSpace Z] {Φ : Set X → Prop}
    (hΦ : CoanalyticOnAnalytic Φ) {A : Set (Z × X)} (hA : AnalyticSet A) :
    AnalyticSet {z | ¬ Φ (Prod.mk z ⁻¹' A)} := by
  rcases isEmpty_or_nonempty Z with hZ | hZ
  · simpa only [eq_empty_of_isEmpty] using analyticSet_empty
  obtain ⟨f, hf, hfs⟩ := PolishSpace.exists_nat_nat_continuous_surjective Z
  have h := (hΦ _ (hA.preimage (hf.prodMap continuous_id))).image_of_continuous hf
  -- By definition of the preimages, the family pulled back by `f` has the section `A_{f w}` at `w`.
  rw [← image_preimage_eq {z | ¬ Φ (Prod.mk z ⁻¹' A)} hfs]
  exact h

/-- A property that is `Π¹₁` on `Π¹₁` for the families indexed by the Baire space is so for the
families indexed by each Polish space. -/
lemma CoanalyticOnCoanalytic.analyticSet_not [PolishSpace X] [PolishSpace Z] {Φ : Set X → Prop}
    (hΦ : CoanalyticOnCoanalytic Φ) {A : Set (Z × X)} (hA : AnalyticSet Aᶜ) :
    AnalyticSet {z | ¬ Φ (Prod.mk z ⁻¹' A)} := by
  simpa [preimage_compl] using (coanalyticOnCoanalytic_iff_compl.1 hΦ).analyticSet_not hA

/-- A countable conjunction of properties that are `Π¹₁` on `Σ¹₁` is `Π¹₁` on `Σ¹₁`. -/
lemma CoanalyticOnAnalytic.forall [Countable ι] {Φ : ι → Set X → Prop}
    (hΦ : ∀ i, CoanalyticOnAnalytic (Φ i)) : CoanalyticOnAnalytic fun s ↦ ∀ i, Φ i s := by
  intro A hA
  simpa only [not_forall, ofPred_exists] using AnalyticSet.iUnion fun i ↦ hΦ i A hA

/-- Being disjoint from a given analytic set is `Π¹₁` on `Σ¹₁`. -/
lemma AnalyticSet.coanalyticOnAnalytic_disjoint [PolishSpace X] {E : Set X} (hE : AnalyticSet E) :
    CoanalyticOnAnalytic fun s ↦ Disjoint s E := by
  intro A hA
  have h := (hA.inter (hE.preimage continuous_snd)).image_of_continuous continuous_fst
  convert h using 1
  ext z
  simp [not_disjoint_iff]

variable [PolishSpace X] [MeasurableSpace X] [BorelSpace X]

/-- **The first reflection theorem**, dual form: if a property of the subsets of a Polish space is
`Π¹₁` on `Σ¹₁`, each analytic set that has the property is contained in a Borel set that has it
[KF26, Theorem D.1]. -/
theorem exists_measurableSet_superset_of_coanalyticOnAnalytic {Φ : Set X → Prop}
    (hΦ : CoanalyticOnAnalytic Φ) {D : Set X} (hD : AnalyticSet D) (hΦD : Φ D) :
    ∃ B, MeasurableSet B ∧ D ⊆ B ∧ Φ B := by
  obtain ⟨F, hF, hDF⟩ := hD.exists_tree
  by_contra! hcon
  let _ : MeasurableSpace (List ℕ → Bool) := borel _
  have : BorelSpace (List ℕ → Bool) := ⟨rfl⟩
  have : PolishSpace Bool := inferInstance
  have hA : AnalyticSet {p : (List ℕ → Bool) × X | HasMonotoneMap (ofCode p.1) (F p.2)} :=
    analyticSet_hasMonotoneMap (fun u ↦ (isClopen_mem_ofCode u).isOpen.measurableSet)
      fun v ↦ (hF v).measurableSet
  refine not_analyticSet_isWellFounded_ofCode (A := ℕ) ?_
  convert hΦ.analyticSet_not hA using 1
  ext z
  simp only [mem_ofPred_eq, preimage_ofPred_eq]
  refine ⟨fun hz ↦ hcon _ (measurableSet_hasMonotoneMap hz fun v ↦ (hF v).measurableSet)
    fun x hx ↦ hasMonotoneMap_of_not_isWellFounded _ ((hDF x).1 hx), fun hz ↦ ?_⟩
  by_contra hwf
  have hzD : {x | HasMonotoneMap (ofCode z) (F x)} = D := by
    ext x
    simp [hasMonotoneMap_iff, hwf, hDF]
  exact hz (hzD ▸ hΦD)

/-- **The first reflection theorem**: if a property of the subsets of a Polish space is `Π¹₁` on
`Π¹₁`, each coanalytic set that has the property contains a Borel set that has it
[Kec95, Theorem 35.10]. -/
theorem exists_measurableSet_subset_of_coanalyticOnCoanalytic {Φ : Set X → Prop}
    (hΦ : CoanalyticOnCoanalytic Φ) {C : Set X} (hC : AnalyticSet Cᶜ) (hΦC : Φ C) :
    ∃ B, MeasurableSet B ∧ B ⊆ C ∧ Φ B := by
  obtain ⟨B, hB, hCB, hΦB⟩ := exists_measurableSet_superset_of_coanalyticOnAnalytic
    (coanalyticOnCoanalytic_iff_compl.1 hΦ) hC (by rwa [compl_compl])
  exact ⟨Bᶜ, hB.compl, compl_subset_comm.1 hCB, hΦB⟩

end MeasureTheory
