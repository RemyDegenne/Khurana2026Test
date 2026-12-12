/-
Copyright (c) 2026 LMLExplore contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LMLExplore contributors
-/
module

public import TauCeti.SetTheory.Descriptive.Tree

/-!
# Comparison of the ranks of descriptive trees

Tau Ceti defines the well-founded descriptive trees and their ordinal ranks. This file compares the
ranks of two trees through the maps between them. A length-preserving monotone map from a tree `S`
to a tree `T` exists exactly when `T` is ill-founded, or `S` and `T` are both well-founded with
`rank S ≤ rank T`. For trees on countable alphabets, the existence of a map is an analytic
condition on the two trees, while the ranks are ordinals: this is how the rank of a family of trees
enters the theory of analytic sets.

The file also joins trees under a common root, which gives well-founded trees of every countable
rank on every infinite alphabet, and encodes the trees on `A` by the functions `List A → Bool`.

## Main definitions

* `Descriptive.Tree.join T`: the tree with a root, and the tree `T a` above the node `[a]`.
* `Descriptive.Tree.HasMonotoneMap S T`: there is a length-preserving monotone map from the nodes
  of `S` to those of `T`.
* `Descriptive.Tree.relabel φ u`: the sequence of the labels that `φ : List A → B` gives to the
  nonempty prefixes of `u`.
* `Descriptive.Tree.ofCode z`: the tree of the sequences whose prefixes are all marked `true` by
  `z : List A → Bool`.

## Main statements

* `Descriptive.Tree.hasMonotoneMap_iff`: a length-preserving monotone map from `S` to `T` exists
  if and only if `T` is ill-founded, or `S` is well-founded and `rank S ≤ rank T`
  [Kec95, §2.E].
* `Descriptive.Tree.hasMonotoneMap_iff_exists_relabel_mem`: such a map is given by one label for
  each node, when the alphabet of `T` is nonempty.
* `Descriptive.Tree.exists_rank_eq_succ`: on an infinite alphabet, each successor of a countable
  ordinal is the rank of a well-founded tree.

## References

* [Kec95] A. S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995.
-/

public section

universe u

open Ordinal Set

namespace Descriptive.Tree

variable {A B C : Type u}

/-! ### Joining trees under a root -/

/-- The **join** of a family of trees: the root `[]`, and the sequences `a :: u` for the nodes `u`
of `T a`. -/
def join (T : A → tree A) : tree A :=
  ⟨{u | ∀ a v, u = a :: v → v ∈ T a}, by
    intro x b hx a v hxv
    exact mem_of_append (y := [b]) (hx a (v ++ [b]) (by simp [hxv]))⟩

@[simp]
lemma nil_mem_join (T : A → tree A) : [] ∈ join T := by
  rintro a v ⟨⟩

@[simp]
lemma cons_mem_join {T : A → tree A} {a : A} {u : List A} : a :: u ∈ join T ↔ u ∈ T a := by
  refine ⟨fun h ↦ h a u rfl, fun h b v hbv ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := List.cons.inj hbv
  exact h

@[simp]
lemma subAt_join (T : A → tree A) (a : A) : subAt (join T) [a] = T a := by
  ext u
  simp

/-- The join of well-founded trees is well-founded. -/
lemma isWellFounded_join {T : A → tree A} (hT : ∀ a, IsWellFounded (T a)) :
    IsWellFounded (join T) := by
  refine isWellFounded_iff_forall_exists_notMem.2 fun f ↦ ?_
  obtain ⟨n, hn⟩ := (hT (f 0)).exists_notMem fun i ↦ f (i + 1)
  exact ⟨n + 1, by simpa [List.ofFn_succ] using hn⟩

/-- The rank of the join of well-founded trees. -/
lemma rank_join {T : A → tree A} (hT : ∀ a, IsWellFounded (T a)) :
    rank (join T) = Order.succ (⨆ a, rank (T a)) := by
  simp [(isWellFounded_join hT).rank_eq_succ_iSup (nil_mem_join T)]

/-- On an infinite alphabet, each successor of a countable ordinal is the rank of a well-founded
tree. -/
theorem exists_rank_eq_succ [Infinite A] {ξ : Ordinal.{u}} (hξ : ξ < ω₁) :
    ∃ T : tree A, IsWellFounded T ∧ rank T = Order.succ ξ := by
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    rcases eq_or_ne ξ 0 with rfl | hξ0
    · exact ⟨join fun _ ↦ ⊥, isWellFounded_join fun _ ↦ isWellFounded_bot, by
        simp [rank_join fun _ : A ↦ isWellFounded_bot]⟩
    -- The alphabet enumerates the ordinals below `ξ`, and the trees of their successors are joined.
    have : Countable (Iio ξ) := (Cardinal.countable_Iio_of_lt_omega_one hξ).to_subtype
    have : Nonempty (Iio ξ) := ⟨⟨0, pos_iff_ne_zero.2 hξ0⟩⟩
    obtain ⟨e, he⟩ := exists_surjective_nat (Iio ξ)
    let f : A → Iio ξ := fun a ↦ e (Function.invFun (Infinite.natEmbedding A) a)
    have hf : Function.Surjective f :=
      he.comp (Function.invFun_surjective (Infinite.natEmbedding A).injective)
    choose T hT hrank using fun η : Iio ξ ↦ ih η η.property (η.property.trans hξ)
    refine ⟨join fun a ↦ T (f a), isWellFounded_join fun a ↦ hT _, ?_⟩
    rw [rank_join fun a ↦ hT _]
    congr 1
    refine le_antisymm (Ordinal.iSup_le fun a ↦ ?_) (le_of_forall_lt fun η hη ↦ ?_)
    · exact (hrank _).trans_le (Order.succ_le_of_lt (f a).property)
    · obtain ⟨a, ha⟩ := hf ⟨η, hη⟩
      refine (Order.lt_succ η).trans_le ?_
      exact (by simp [hrank, ha] : Order.succ η = rank (T (f a))).trans_le
        (Ordinal.le_iSup (fun a ↦ rank (T (f a))) a)

/-! ### Length-preserving monotone maps -/

/-- There is a **length-preserving monotone map** from the tree `S` to the tree `T`: a map `h` that
sends the nodes of `S` to nodes of `T` of the same length, and the prefixes of a node to prefixes of
its image. The values of `h` outside `S` play no role. -/
def HasMonotoneMap (S : tree A) (T : tree B) : Prop :=
  ∃ h : List A → List B, (∀ u ∈ S, h u ∈ T ∧ (h u).length = u.length) ∧
    ∀ v ∈ S, ∀ u, u <+: v → h u <+: h v

lemma hasMonotoneMap_def {S : tree A} {T : tree B} :
    HasMonotoneMap S T ↔ ∃ h : List A → List B, (∀ u ∈ S, h u ∈ T ∧ (h u).length = u.length) ∧
      ∀ v ∈ S, ∀ u, u <+: v → h u <+: h v :=
  Iff.rfl

/-- A tree maps to each larger tree. -/
lemma hasMonotoneMap_of_le {S T : tree A} (h : S ≤ T) : HasMonotoneMap S T :=
  ⟨id, fun _ hu ↦ ⟨h hu, rfl⟩, fun _ _ _ huv ↦ huv⟩

@[refl]
lemma HasMonotoneMap.refl (S : tree A) : HasMonotoneMap S S :=
  hasMonotoneMap_of_le le_rfl

lemma HasMonotoneMap.trans {R : tree A} {S : tree B} {T : tree C} (hRS : HasMonotoneMap R S)
    (hST : HasMonotoneMap S T) : HasMonotoneMap R T := by
  obtain ⟨g, hg, hg'⟩ := hRS
  obtain ⟨h, hh, hh'⟩ := hST
  exact ⟨h ∘ g, fun u hu ↦ ⟨(hh _ (hg u hu).1).1, (hh _ (hg u hu).1).2.trans (hg u hu).2⟩,
    fun v hv u huv ↦ hh' _ (hg v hv).1 _ (hg' v hv u huv)⟩

/-- The empty tree maps to every tree. -/
@[simp]
lemma hasMonotoneMap_bot (T : tree B) : HasMonotoneMap (⊥ : tree A) T :=
  ⟨fun _ ↦ [], fun _ hu ↦ absurd hu (by simp), fun _ hv ↦ absurd hv (by simp)⟩

/-- Every tree maps to an ill-founded tree. -/
lemma hasMonotoneMap_of_not_isWellFounded (S : tree A) {T : tree B} (hT : ¬ IsWellFounded T) :
    HasMonotoneMap S T := by
  obtain ⟨f, hf⟩ := not_isWellFounded_iff.1 hT
  refine ⟨fun u ↦ List.ofFn fun i : Fin u.length ↦ f i, fun u _ ↦ ⟨hf _, by simp⟩, ?_⟩
  rintro _ - u ⟨w, rfl⟩
  exact ⟨List.ofFn fun i : Fin w.length ↦ f (u.length + i),
    List.ext_getElem (by simp) fun n _ _ ↦ by
      rcases lt_or_ge n u.length with hn | hn <;> simp [hn]⟩

/-- A tree that maps to a well-founded tree is well-founded. -/
lemma HasMonotoneMap.isWellFounded {S : tree A} {T : tree B} (h : HasMonotoneMap S T)
    (hT : IsWellFounded T) : IsWellFounded S := by
  obtain ⟨h, hmem, hmono⟩ := h
  let g : S → T := fun u ↦ ⟨h u, (hmem u u.property).1⟩
  refine isWellFounded_iff.2 (Subrelation.wf (r := InvImage (ChildRel T) g) ?_
    (InvImage.wf g (isWellFounded_iff.1 hT)))
  intro v u huv
  obtain ⟨a, ha⟩ := childRel_iff.1 huv
  obtain ⟨w, hw⟩ := hmono v v.property u ⟨[a], ha.symm⟩
  have hlen : w.length = 1 := by
    have hv := (hmem v v.property).2
    rw [← hw, List.length_append, (hmem u u.property).2, ha, List.length_append] at hv
    simpa using hv
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.1 hlen
  exact childRel_iff.2 ⟨b, hw.symm⟩

/-- **Recursion for the length-preserving monotone maps.** A nonempty tree `S` maps to `T` if and
only if `T` is nonempty and, for each child `[a]` of the root of `S`, the tree above `[a]` in `S`
maps to the tree above some `[b]` in `T`. -/
lemma hasMonotoneMap_iff_forall_exists_subAt {S : tree A} {T : tree B} (hS : [] ∈ S) :
    HasMonotoneMap S T ↔
      [] ∈ T ∧ ∀ a, [a] ∈ S → ∃ b, HasMonotoneMap (subAt S [a]) (subAt T [b]) := by
  constructor
  · rintro ⟨h, hmem, hmono⟩
    refine ⟨mem_of_prefix List.nil_prefix (hmem [] hS).1, fun a ha ↦ ?_⟩
    obtain ⟨b, hb⟩ := List.length_eq_one_iff.1 (hmem [a] ha).2
    have hcons (u : List A) (hu : a :: u ∈ S) : b :: (h (a :: u)).tail = h (a :: u) := by
      obtain ⟨w, hw⟩ := hb ▸ hmono (a :: u) hu [a] ⟨u, rfl⟩
      simp [← hw]
    refine ⟨b, fun u ↦ (h (a :: u)).tail, fun u hu ↦ ⟨?_, ?_⟩, fun v hv u huv ↦ ?_⟩
    · simpa [hcons u hu] using (hmem (a :: u) hu).1
    · simp [(hmem (a :: u) hu).2]
    · have huv' : a :: u <+: a :: v := List.cons_prefix_cons.2 ⟨rfl, huv⟩
      have hle := hmono (a :: v) hv (a :: u) huv'
      rw [← hcons u (mem_of_prefix huv' hv), ← hcons v hv] at hle
      exact (List.cons_prefix_cons.1 hle).2
  · rintro ⟨hT, hch⟩
    choose b h hmem hmono using hch
    classical
    let g : List A → List B := fun u ↦
      u.rec [] fun a v _ ↦ if ha : [a] ∈ S then b a ha :: h a ha v else []
    refine ⟨g, fun u hu ↦ ?_, fun v hv u huv ↦ ?_⟩
    · cases u with
      | nil => exact ⟨hT, rfl⟩
      | cons a v =>
        have ha := singleton_mem S hu
        simpa [g, ha] using hmem a ha v hu
    · cases u with
      | nil => exact List.nil_prefix
      | cons a u =>
        obtain ⟨w, rfl⟩ := huv
        have ha := singleton_mem S hv
        simpa [g, ha] using hmono a ha (u ++ w) hv u ⟨w, rfl⟩

/-- In a nonempty well-founded tree, the trees above the children of the root have a smaller
rank. -/
lemma IsWellFounded.rank_subAt_singleton_lt {S : tree A} (hS : IsWellFounded S) (hS0 : [] ∈ S)
    (a : A) : rank (Tree.subAt S [a]) < rank S := by
  rw [hS.rank_eq_succ_iSup hS0, Order.lt_succ_iff]
  exact Ordinal.le_iSup (fun a ↦ rank (Tree.subAt S [a])) a

/-- Between well-founded trees, a length-preserving monotone map exists if and only if the ranks are
in the same order. -/
lemma IsWellFounded.hasMonotoneMap_iff_rank_le {S : tree A} {T : tree B} (hS : IsWellFounded S)
    (hT : IsWellFounded T) : HasMonotoneMap S T ↔ rank S ≤ rank T := by
  induction hξ : rank S using WellFoundedLT.induction generalizing S T with
  | ind ξ ih =>
    subst hξ
    by_cases hS0 : [] ∈ S
    swap
    · simp [tree_eq_bot.2 hS0]
    have hlt (a : A) := hS.rank_subAt_singleton_lt hS0 a
    have hiff (a : A) (b : B) :
        HasMonotoneMap (Tree.subAt S [a]) (Tree.subAt T [b]) ↔
          rank (Tree.subAt S [a]) ≤ rank (Tree.subAt T [b]) :=
      ih _ (hlt a) (hS.subAt _) (hT.subAt _) rfl
    simp only [hasMonotoneMap_iff_forall_exists_subAt hS0, hiff]
    refine ⟨fun ⟨hT0, h⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [hS.rank_eq_succ_iSup hS0, hT.rank_eq_succ_iSup hT0, Order.succ_le_succ_iff]
      refine Ordinal.iSup_le fun a ↦ ?_
      by_cases ha : [a] ∈ S
      · obtain ⟨b, hb⟩ := h a ha
        exact hb.trans (Ordinal.le_iSup (fun b ↦ rank (Tree.subAt T [b])) b)
      · simp [rank_subAt_eq_zero_of_notMem ha]
    · have hT0 : [] ∈ T := by
        by_contra hT0
        exact ((hS.rank_pos hS0).trans_le h).ne' (rank_eq_zero_of_notMem hT0)
      refine ⟨hT0, fun a ha ↦ ?_⟩
      -- The rank of the tree above `[a]` is a successor, so that a supremum reaches it only if one
      -- of its terms does.
      by_contra! hb
      have ha0 : [] ∈ Tree.subAt S [a] := by simpa using ha
      have hle := (hlt a).trans_le h
      rw [hT.rank_eq_succ_iSup hT0, Order.lt_succ_iff] at hle
      refine hle.not_gt ?_
      rw [(hS.subAt [a]).rank_eq_succ_iSup ha0] at hb ⊢
      exact Order.lt_succ_of_le (Ordinal.iSup_le fun b ↦ Order.lt_succ_iff.1 (hb b))

/-- **Comparison of ranks by maps.** There is a length-preserving monotone map from `S` to `T` if
and only if `T` is ill-founded, or `S` is well-founded and `rank S ≤ rank T`
[Kec95, §2.E]. -/
theorem hasMonotoneMap_iff {S : tree A} {T : tree B} :
    HasMonotoneMap S T ↔ ¬ IsWellFounded T ∨ IsWellFounded S ∧ rank S ≤ rank T := by
  by_cases hT : IsWellFounded T
  · by_cases hS : IsWellFounded S
    · simp [hT, hS, hS.hasMonotoneMap_iff_rank_le hT]
    · simpa [hT, hS] using fun h ↦ hS (h.isWellFounded hT)
  · simp [hT, hasMonotoneMap_of_not_isWellFounded S hT]

/-! ### Maps given by labels -/

/-- The **relabelling** of a sequence `u` by `φ : List A → B`: the sequence of the labels that `φ`
gives to the nonempty prefixes of `u`. -/
def relabel (φ : List A → B) (u : List A) : List B :=
  u.inits.tail.map φ

lemma relabel_def (φ : List A → B) (u : List A) : relabel φ u = u.inits.tail.map φ :=
  (rfl)

@[simp]
lemma relabel_nil (φ : List A → B) : relabel φ [] = [] := by
  simp [relabel]

@[simp]
lemma relabel_append_singleton (φ : List A → B) (u : List A) (a : A) :
    relabel φ (u ++ [a]) = relabel φ u ++ [φ (u ++ [a])] := by
  cases u <;> simp [relabel, List.inits_append]

@[simp]
lemma length_relabel (φ : List A → B) (u : List A) : (relabel φ u).length = u.length := by
  simp [relabel]

@[gcongr]
lemma relabel_prefix_relabel (φ : List A → B) {u v : List A} (huv : u <+: v) :
    relabel φ u <+: relabel φ v := by
  obtain ⟨w, rfl⟩ := huv
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    rw [← List.append_assoc, relabel_append_singleton]
    exact ih.trans (List.prefix_append _ _)

/-- When the alphabet of `T` is nonempty, a length-preserving monotone map from `S` to `T` exists if
and only if the nodes of `S` have labels that send each node of `S` to a node of `T`. -/
lemma hasMonotoneMap_iff_exists_relabel_mem [Nonempty B] {S : tree A} {T : tree B} :
    HasMonotoneMap S T ↔ ∃ φ : List A → B, ∀ u ∈ S, relabel φ u ∈ T := by
  refine ⟨fun ⟨h, hmem, hmono⟩ ↦ ?_, fun ⟨φ, hφ⟩ ↦
    ⟨relabel φ, fun u hu ↦ ⟨hφ u hu, length_relabel φ u⟩, fun _ _ _ ↦ relabel_prefix_relabel φ⟩⟩
  obtain ⟨b⟩ := ‹Nonempty B›
  refine ⟨fun u ↦ (h u).getLastD b, fun u hu ↦ ?_⟩
  suffices relabel (fun u ↦ (h u).getLastD b) u = h u by
    rw [this]
    exact (hmem u hu).1
  induction u using List.reverseRecOn with
  | nil => simpa using (List.length_eq_zero_iff.1 (hmem [] hu).2).symm
  | append_singleton u a ih =>
    have hu' : u ∈ S := mem_of_append hu
    obtain ⟨w, hw⟩ := hmono _ hu u (List.prefix_append u [a])
    have hlen := (hmem _ hu).2
    rw [← hw, List.length_append, (hmem u hu').2, List.length_append] at hlen
    obtain ⟨c, rfl⟩ := List.length_eq_one_iff.1 (by simpa using hlen)
    rw [relabel_append_singleton, ih hu', ← hw]
    simp

/-! ### Codes of trees -/

/-- The tree that `z : List A → Bool` **encodes**: the sequences whose prefixes are all marked
`true`. Each tree is encoded by its indicator function. -/
def ofCode (z : List A → Bool) : tree A :=
  ⟨{u | ∀ v, v <+: u → z v = true}, fun u a hu v hv ↦ hu v (hv.trans (u.prefix_append [a]))⟩

@[simp]
lemma mem_ofCode {z : List A → Bool} {u : List A} :
    u ∈ ofCode z ↔ ∀ v, v <+: u → z v = true :=
  Iff.rfl

/-- Each tree has a code. -/
lemma ofCode_surjective : Function.Surjective (ofCode : (List A → Bool) → tree A) := by
  classical
  intro T
  refine ⟨fun u ↦ decide (u ∈ T), ?_⟩
  ext u
  simpa using ⟨fun h ↦ h u List.prefix_rfl, fun h v hv ↦ mem_of_prefix hv h⟩

/-- For each sequence, the codes of the trees that contain it form an open and closed set. -/
lemma isClopen_mem_ofCode (u : List A) : IsClopen {z : List A → Bool | u ∈ ofCode z} := by
  have h : {z : List A → Bool | u ∈ ofCode z} = ⋂ v ∈ {v | v <+: u}, {z | z v = true} := by
    ext z
    simp
  rw [h]
  refine (List.finite_toSet u.inits |>.subset fun v hv ↦ ?_).isClopen_biInter fun v _ ↦
    (isClopen_discrete {true}).preimage (continuous_apply v)
  simpa using hv

end Descriptive.Tree
