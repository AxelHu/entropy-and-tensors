import ToleranceClocks.Number

/-! Private padding preserves criticality and recovers one extra vertex at a short edge. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {V α : Type} [DecidableEq V] [DecidableEq α]
  {I : Finset α} {E : α → Finset V} {t r : ℕ}

def pad (r : ℕ) (E : α → Finset V) (i : α) : Finset (V ⊕ α × ℕ) :=
  (E i).image Sum.inl ∪ (range (r - #(E i))).image fun n => Sum.inr (i,n)

@[simp] lemma old_mem {x : V} {i : α} :
    Sum.inl x ∈ pad r E i ↔ x ∈ E i := by simp [pad]

lemma pad_size {i : α} (he : #(E i) ≤ r) : #(pad r E i) = r := by
  unfold pad
  rw [card_union_of_disjoint,card_image_of_injective _ Sum.inl_injective,
      card_image_of_injective _ (show Function.Injective
        (fun n : ℕ => (Sum.inr (i,n) : V ⊕ α × ℕ)) by intro n m; simp),card_range]
  · omega
  apply disjoint_left.mpr
  intro z hz hu
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  simp at hu

lemma pad_critical (h : Critical t I E) (hE : ∀ i ∈ I, (E i).Nonempty) (r : ℕ) :
    Critical t I (pad r E) := by
  constructor
  · intro i hi
    obtain ⟨D,hd,hx,hh⟩ := h.1 i hi
    refine ⟨D.image Sum.inl,card_image_le.trans hd,disjoint_left.mpr ?_,?_⟩
    · intro z hz he
      obtain ⟨x,ht,rfl⟩ := mem_image.mp hz
      exact disjoint_left.mp hx ht (old_mem.mp he)
    intro j hj e
    obtain ⟨x,he,hx⟩ := hh _ hj e
    exact ⟨_,old_mem.mpr he,mem_image_of_mem _ hx⟩
  intro D hd hc
  obtain ⟨a,ha,_⟩ := not_cover h (show #(∅ : Finset V) ≤ t by simp)
  obtain ⟨v,_⟩ := hE a ha
  have h' (i : α) : ∃ x : V, i ∈ I → x ∈ E i := by
    by_cases hi : i ∈ I
    · obtain ⟨x,hx⟩ := hE _ hi
      exact ⟨x,fun _ => hx⟩
    exact ⟨v,fun e => (hi e).elim⟩
  choose p hp using h'
  let f : V ⊕ α × ℕ → V := Sum.elim id (fun z => p z.1)
  apply h.2 (D.image f) (card_image_le.trans hd)
  intro i hi
  obtain ⟨y,hy,hD⟩ := hc i hi
  refine ⟨f y,?_,mem_image_of_mem f hD⟩
  rcases mem_union.mp hy with he | he
  · obtain ⟨x,hx,rfl⟩ := mem_image.mp he
    exact hx
  obtain ⟨n,_,rfl⟩ := mem_image.mp he
  exact hp i hi

theorem padded (h : Critical t I E) (hE : ∀ i ∈ I, (E i).Nonempty)
    (he : ∀ i ∈ I, #(E i) ≤ r) (hs : ∃ i ∈ I, #(E i) < r) :
    #(I.biUnion E) + 1 ≤ eta r (t+1) := by
  obtain ⟨i,hi,hi'⟩ := hs
  have hc := support_le (pad_critical h hE r) (fun i hi => pad_size (he i hi))
  let z : V ⊕ α × ℕ := Sum.inr (i,0)
  have hm : z ∈ I.biUnion (pad r E) := mem_biUnion.mpr
    ⟨i,hi,mem_union_right _ (mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩)⟩
  have ha : insert z ((I.biUnion E).image Sum.inl) ⊆ I.biUnion (pad r E) := by
    refine insert_subset hm ?_
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨j,hj,he⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨j,hj,old_mem.mpr he⟩
  have hb := (card_le_card ha).trans hc
  rwa [card_insert_of_notMem (by simp [z]),card_image_of_injective _ Sum.inl_injective] at hb

end ToleranceClocks
