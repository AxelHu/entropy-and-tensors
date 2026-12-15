import ExactTuza.Critical

/-! All complements of b-subsets of a common block form a critical hypergraph. Counting private padding is exact. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

open ToleranceClocks

variable {V ι : Type} [DecidableEq V] {X : Finset V} {a b n : ℕ}

lemma block_critical (h : b < #X) :
    Critical b (X.powersetCard b) (fun D => X \ D) := by
  constructor
  · intro i hi
    obtain ⟨hi,he⟩ := mem_powersetCard.mp hi
    refine ⟨i,he.le,disjoint_left.mpr (fun x hx hx' => (mem_sdiff.mp hx').2 hx),?_⟩
    intro j hj ne
    obtain ⟨_,hf⟩ := mem_powersetCard.mp hj
    have hh : ¬ i ⊆ j := fun e => ne (eq_of_subset_of_card_le e (by omega)).symm
    obtain ⟨x,hx,hm⟩ := not_subset.mp hh
    exact ⟨x,mem_sdiff.mpr ⟨hi hx,hm⟩,hx⟩
  intro D hd hc
  obtain ⟨i,hi,hx,he⟩ := exists_subsuperset_card_eq
    (inter_subset_right : D ∩ X ⊆ X) (card_le_card inter_subset_left |>.trans hd) h.le
  obtain ⟨x,hx,hm⟩ := hc i (mem_powersetCard.mpr ⟨hx,he⟩)
  exact (mem_sdiff.mp hx).2 (hi (mem_inter.mpr ⟨hm,(mem_sdiff.mp hx).1⟩))

lemma block_support (h : b < #X) : (X.powersetCard b).biUnion (fun D => X \ D) = X := by
  ext x
  constructor
  · intro hm
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hm
    exact (mem_sdiff.mp hi).1
  intro hx
  obtain ⟨i,hi,he⟩ := exists_subset_card_eq (show b ≤ #(X.erase x) by
    rw [card_erase_of_mem hx]; omega)
  refine mem_biUnion.mpr ⟨i,mem_powersetCard.mpr ⟨hi.trans (erase_subset _ _),he⟩,?_⟩
  exact mem_sdiff.mpr ⟨hx,fun e => (mem_erase.mp (hi e)).1 rfl⟩

lemma pad_count [DecidableEq ι] {I : Finset ι} {E : ι → Finset V}
    (a : ℕ) (he : ∀ i ∈ I, #(E i) = n) :
    #(I.biUnion (pad a E)) = #(I.biUnion E)+ #I*(a-n) := by
  unfold pad
  rw [biUnion_union,← biUnion_image,card_union_of_disjoint,
    card_image_of_injective _ Sum.inl_injective]
  · congr 1
    rw [card_biUnion]
    · apply sum_const_nat
      intro i hi
      rw [card_image_of_injective _ (show Function.Injective
        (fun j : ℕ => (Sum.inr (i,j) : V ⊕ ι × ℕ)) by intro j k; simp),card_range,he i hi]
    · intro i _ j _ hij
      apply disjoint_left.mpr
      intro z hi hj
      obtain ⟨k,_,rfl⟩ := mem_image.mp hi
      obtain ⟨l,_,h⟩ := mem_image.mp hj
      exact hij (congrArg Prod.fst (Sum.inr.inj h)).symm
  apply disjoint_left.mpr
  intro z hi hj
  obtain ⟨x,_,rfl⟩ := mem_image.mp hi
  simp at hj

end ExactTuza
