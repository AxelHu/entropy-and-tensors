import TolerancePairs.Outer
import TolerancePairs.Exact

/-! Each fixed outside label takes five labels at most; distinct labels do not interfere. -/
noncomputable section
namespace TolerancePairs
open Finset ToleranceTrees
open scoped Classical

variable {V : Type*} [DecidableEq V] {K : Family V}
  {A B D S I : Finset V} {x : V}

lemma outer_piece (hk : Closed K) (hc : Collapses 2 K)
    (hf : Free K A B) (ha : #A ≤ 2) (hn : A.Nonempty)
    (D : Finset V) (hx : x ∉ B) :
    Piece 5 (outer K A B D x) := by
  have ht : A ∉ link K x := fun e =>
    hx (hf.2.2 _ (mem_link.mp e) (subset_insert _ _) (mem_insert_self _ _))
  have h := centres (closed_link hk) (flag_link hk hc hf.2.1)
    (exact_link hk hc hf.2.1 hx) hf.1 ha hn ht D
  apply sector_piece _ _ h
  · have hl := card_insert_le x A
    omega
  exact disjoint_insert_left.mpr ⟨fun e => hx (mem_sdiff.mp e).1,sdiff_disjoint.symm⟩

theorem group (hk : Closed K) (hc : Collapses 2 K)
    (hf : Free K A B) (ha : #A ≤ 2) (hn : A.Nonempty)
    (D : Finset V) (hi : ∀ x ∈ I, x ∉ B) :
    Piece 5 (I.biUnion (outer K A B D)) := by
  induction I using Finset.induction_on with
  | empty =>
    rw [biUnion_empty]
    exact .empty
  | @insert x I hx ih =>
    rw [biUnion_insert]
    have hx' := hi x (mem_insert_self _ _)
    apply (outer_piece hk hc hf ha hn D hx').join
      (ih (fun _ h => hi _ (mem_insert_of_mem h)))
    intro S hs T ht h
    obtain ⟨y,hy,hh⟩ := mem_biUnion.mp ht
    have e := sdiff_subset_sdiff h (Subset.rfl : B ⊆ B)
    rw [unique_outer hf.1 hx' hs,unique_outer hf.1 (hi y (mem_insert_of_mem hy)) hh,
      singleton_subset_iff,mem_singleton] at e
    exact hx (e.symm ▸ hy)

def inner (A B D : Finset V) := B.powerset.filter fun S => A ⊆ S ∧ Disjoint A D

@[simp] lemma mem_inner :
    S ∈ inner A B D ↔ S ⊆ B ∧ A ⊆ S ∧ Disjoint A D := by simp [inner]

lemma inner_piece (ha : #A ≤ 2) (B D : Finset V) : Piece 5 (inner A B D) := by
  by_cases hd : Disjoint A D
  · apply Piece.interval (b:=B) (show #A ≤ 5 by omega)
    intro S
    simp [hd,and_comm]
  rw [show inner A B D = ∅ by ext; simp [hd]]
  exact .empty

lemma both (hk : Closed K) (hc : Collapses 2 K)
    (hf : Free K A B) (ha : #A ≤ 2) (hn : A.Nonempty)
    (D : Finset V) :
    Piece 5 ((D \ B).biUnion (outer K A B D) ∪ inner A B D) := by
  apply (group hk hc hf ha hn D (fun _ h => (mem_sdiff.mp h).2)).join (inner_piece ha B D)
  intro S hs T ht h
  obtain ⟨x,hx,he⟩ := mem_biUnion.mp hs
  have e := unique_outer hf.1 (mem_sdiff.mp hx).2 he
  rw [sdiff_eq_empty_iff_subset.mpr (h.trans (mem_inner.mp ht).1)] at e
  simp at e

end TolerancePairs
