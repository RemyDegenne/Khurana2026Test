/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import Khurana2026Test.ForLMLExplore.SetTheory.Descriptive.Tree
import LMLExplore.MeasureTheory.Constructions.Polish.Basic
import LMLExplore.Topology.MetricSpace.PiNat

/-!
# Analytic sets and the ranks of trees

An analytic set is the set of the points `x` at which a family of trees `F x` on `ℕ` is ill-founded,
where `{x | u ∈ F x}` is closed for each sequence `u`. The rank of `F x` then measures the points
outside the set: the points of rank at most a countable ordinal form a Borel set. This is the
`Π¹₁`-rank of the coanalytic sets.

The file proves this representation, the measurability of the sets that the rank defines, and the
analyticity of the comparison of two families of trees by length-preserving monotone maps. With the
boundedness theorem of Tau Ceti (`MeasureTheory.AnalyticSet.exists_treeRank_lt_omega_one`), it
deduces that the codes of the well-founded trees do not form an analytic set.

## Main statements

* `MeasureTheory.AnalyticSet.exists_tree`: an analytic set of a Hausdorff space is the set of the
  points at which a family of trees on `ℕ`, with closed node sets, is ill-founded.
* `Descriptive.Tree.measurableSet_hasMonotoneMap`: for a well-founded tree `S` and a
  measurable family of trees `F`, the points `x` such that `S` maps to `F x` form a measurable set.
* `Descriptive.Tree.measurableSet_isWellFounded_and_rank_le`: the points at which a measurable
  family of trees is well-founded with rank at most a countable ordinal form a measurable set.
* `Descriptive.Tree.analyticSet_hasMonotoneMap`: for two measurable families of trees on
  Polish spaces, the pairs of points whose trees are related by a map form an analytic set.
* `Descriptive.Tree.not_analyticSet_isWellFounded_ofCode`: on an infinite countable alphabet,
  the codes of the well-founded trees do not form an analytic set.

## References

* [Kec95] A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995.
-/

public section

universe u

open Ordinal Set Topology

namespace Descriptive.Tree

variable {A B : Type u} [Countable A] [Countable B]

section Measurable

variable {X : Type*} [MeasurableSpace X]

/-- For a well-founded tree `S` and a measurable family of trees `F`, the points `x` such that `S`
maps to `F x` by a length-preserving monotone map form a measurable set. -/
lemma measurableSet_hasMonotoneMap {S : tree A} (hS : IsWellFounded S) {F : X → tree B}
    (hF : ∀ v, MeasurableSet {x | v ∈ F x}) : MeasurableSet {x | HasMonotoneMap S (F x)} := by
  induction hξ : rank S using WellFoundedLT.induction generalizing S F with
  | ind ξ ih =>
    subst hξ
    by_cases hS0 : [] ∈ S
    swap
    · simp [tree_eq_bot.2 hS0]
    simp only [hasMonotoneMap_iff_forall_exists_subAt hS0, ofPred_and, ofPred_forall,
      ofPred_exists]
    refine (hF []).inter (MeasurableSet.iInter fun a ↦ MeasurableSet.iInter fun _ ↦
      MeasurableSet.iUnion fun b ↦ ?_)
    exact ih _ (hS.rank_subAt_singleton_lt hS0 a) (hS.subAt [a]) (fun v ↦ by simpa using hF _) rfl

/-- The points at which a measurable family of trees is well-founded with rank at most a countable
ordinal form a measurable set. -/
lemma measurableSet_isWellFounded_and_rank_le {F : X → tree B}
    (hF : ∀ v, MeasurableSet {x | v ∈ F x}) {ξ : Ordinal.{u}} (hξ : ξ < ω₁) :
    MeasurableSet {x | IsWellFounded (F x) ∧ rank (F x) ≤ ξ} := by
  -- These are the points `x` such that a tree of rank `ξ + 1` does not map to `F x`.
  obtain ⟨S, hS, hSξ⟩ := exists_rank_eq_succ (A := ULift.{u} ℕ) hξ
  convert (measurableSet_hasMonotoneMap hS hF).compl using 1
  ext x
  simp [hasMonotoneMap_iff, hS, hSξ]

end Measurable

section Analytic

variable {X Z : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]

omit [Countable A] [Countable B] in
/-- For a finite sequence of nodes and a finite sequence of labels, the labellings that send the one
to the other form an open and closed set. -/
lemma isClopen_map_eq [TopologicalSpace B] [DiscreteTopology B] (l : List A) (w : List B) :
    IsClopen {φ : A → B | l.map φ = w} := by
  induction l generalizing w with
  | nil => by_cases hw : [] = w <;> simp [hw, isClopen_univ, isClopen_empty]
  | cons a l ih =>
    cases w with
    | nil => simp [isClopen_empty]
    | cons b w =>
      simp only [List.map_cons, List.cons.injEq, ofPred_and]
      exact ((isClopen_discrete {b}).preimage (continuous_apply a)).inter (ih w)

/-- For two measurable families of trees on Polish spaces, the pairs `(z, x)` such that the tree
`S z` maps to the tree `F x` by a length-preserving monotone map form an analytic set. -/
lemma analyticSet_hasMonotoneMap {S : Z → tree A} (hS : ∀ u, MeasurableSet {z | u ∈ S z})
    {F : X → tree B} (hF : ∀ v, MeasurableSet {x | v ∈ F x}) :
    MeasureTheory.AnalyticSet {p : Z × X | HasMonotoneMap (S p.1) (F p.2)} := by
  rcases isEmpty_or_nonempty B with hB | hB
  · -- On an empty alphabet, a tree has at most one node.
    have h : {p : Z × X | HasMonotoneMap (S p.1) (F p.2)} = {p | [] ∈ S p.1}ᶜ ∪
        {p | [] ∈ F p.2} ∩ ⋂ a, {p | [a] ∈ S p.1}ᶜ := by
      ext p
      by_cases hp : [] ∈ S p.1
      · simp [hasMonotoneMap_iff_forall_exists_subAt hp, hp]
      · simp [tree_eq_bot.2 hp]
    rw [h]
    exact (((hS []).preimage measurable_fst).compl.union (((hF []).preimage measurable_snd).inter
      (MeasurableSet.iInter fun a ↦ ((hS [a]).preimage measurable_fst).compl))).analyticSet
  let _ : TopologicalSpace B := ⊥
  have : DiscreteTopology B := ⟨rfl⟩
  let _ : MeasurableSpace (List A → B) := borel _
  have : BorelSpace (List A → B) := ⟨rfl⟩
  have : PolishSpace B := inferInstance
  -- The set is the projection of the set of the triples `((z, x), φ)` such that the labels `φ`
  -- define a map from `S z` to `F x`.
  have hmeas : MeasurableSet {p : (Z × X) × (List A → B) |
      ∀ u ∈ S p.1.1, relabel p.2 u ∈ F p.1.2} := by
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun u ↦ ?_
    have h : {p : (Z × X) × (List A → B) | u ∈ S p.1.1 → relabel p.2 u ∈ F p.1.2} =
        {p | u ∈ S p.1.1}ᶜ ∪ ⋃ v : List B, {p | relabel p.2 u = v} ∩ {p | v ∈ F p.1.2} := by
      ext p
      simp [imp_iff_not_or]
    rw [h]
    refine ((hS u).preimage (measurable_fst.comp measurable_fst)).compl.union
      (MeasurableSet.iUnion fun v ↦ ?_)
    refine MeasurableSet.inter ?_ ((hF v).preimage (measurable_snd.comp measurable_fst))
    simp only [relabel_def]
    exact (isClopen_map_eq u.inits.tail v).isOpen.measurableSet.preimage measurable_snd
  convert hmeas.analyticSet.image_of_continuous continuous_fst using 1
  ext p
  simp [hasMonotoneMap_iff_exists_relabel_mem]

/-- On an infinite countable alphabet, the codes of the well-founded trees do not form an analytic
set: their ranks would be bounded by a countable ordinal. -/
theorem not_analyticSet_isWellFounded_ofCode [Infinite A] :
    ¬ MeasureTheory.AnalyticSet {z : List A → Bool | IsWellFounded (ofCode z)} := by
  intro h
  obtain ⟨β, hβ, hlt⟩ := h.exists_treeRank_lt_omega_one_of_isClosed ofCode (fun _ hz ↦ hz)
    fun u ↦ (isClopen_mem_ofCode u).isClosed
  obtain ⟨T, hT, hTβ⟩ := exists_rank_eq_succ (A := A) hβ
  obtain ⟨z, rfl⟩ := ofCode_surjective T
  exact ((Order.lt_succ β).trans (hTβ ▸ hlt z hT)).false

end Analytic

end Descriptive.Tree

namespace MeasureTheory

open Descriptive Descriptive.Tree PiNat

/-- **Tree representation of analytic sets.** An analytic set of a Hausdorff space is the set of the
points at which a family of trees on `ℕ`, whose node sets `{x | u ∈ F x}` are closed, is
ill-founded. -/
theorem AnalyticSet.exists_tree {X : Type*} [TopologicalSpace X] [T2Space X] {D : Set X}
    (hD : AnalyticSet D) : ∃ F : X → tree ℕ, (∀ u, IsClosed {x | u ∈ F x}) ∧
      ∀ x, x ∈ D ↔ ¬ IsWellFounded (F x) := by
  rcases D.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ ↦ ⊥, by simp, by simp⟩
  obtain ⟨g, hg, rfl⟩ := hD.exists_continuous_range_eq hne
  -- The nodes of `F x` are the `u` such that `x` is in the closure of the image by `g` of the
  -- sequences that start with `u`.
  let cyl : List ℕ → Set (ℕ → ℕ) := fun u ↦ {w | ∀ n (hn : n < u.length), w n = u[n]}
  have hcyl (f : ℕ → ℕ) (n : ℕ) : cyl (List.ofFn fun i : Fin n ↦ f i) = cylinder f n := by
    ext w
    simp [cyl]
  have hanti (u : List ℕ) (a : ℕ) : cyl (u ++ [a]) ⊆ cyl u := fun w hw n hn ↦ by
    have hn' : n < (u ++ [a]).length := hn.trans_le (u.prefix_append [a]).length_le
    exact (hw n hn').trans (List.getElem_append_left hn)
  let F : X → tree ℕ := fun x ↦ ⟨{u | x ∈ closure (g '' cyl u)}, fun u a hu ↦
    closure_mono (image_mono (hanti u a)) hu⟩
  have hF (x : X) (u : List ℕ) : u ∈ F x ↔ x ∈ closure (g '' cyl u) := Iff.rfl
  refine ⟨F, fun u ↦ by simp [hF], fun x ↦ ?_⟩
  simp only [not_isWellFounded_iff, hF, hcyl, mem_range]
  refine exists_congr fun f ↦ ⟨?_, fun h ↦ ?_⟩
  · rintro rfl n
    exact subset_closure (mem_image_of_mem g (self_mem_cylinder f n))
  · by_contra hne
    obtain ⟨U, V, hU, hV, hfU, hxV, hUV⟩ := t2_separation hne
    obtain ⟨n, hn⟩ := exists_cylinder_subset (hg.continuousAt.preimage_mem_nhds (hU.mem_nhds hfU))
    have hsub : closure (g '' cylinder f n) ⊆ Vᶜ :=
      closure_minimal ((image_subset_iff.2 hn).trans hUV.subset_compl_right) hV.isClosed_compl
    exact hsub (h n) hxV

end MeasureTheory
