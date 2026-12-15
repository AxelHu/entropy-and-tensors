import ValuedHulls.Slots

/-! Pass from labelled slots to genuinely unordered partitions, keeping one fixed singleton. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

variable {E X C : Type*} [Fintype X] [Fintype C] {m : ℕ} {σ τ : X → C}

def cell (u : Option X ≃ E) (σ : X → C) (c : C) :=
  (slots σ c).map (Function.Embedding.some.trans u.toEmbedding)

def parts (u : Option X ≃ E) (σ : X → C) :=
  insert {u none} (univ.image (cell u σ))

@[simp] lemma mem_parts {S : Finset E} {u : Option X ≃ E} :
    S ∈ parts u σ ↔ S = {u none} ∨ ∃ c, cell u σ c = S := by
  simp [parts]

variable (u : Option X ≃ E)

omit [Fintype C] in
@[simp] lemma mem_cell (σ : X → C) (c : C) (x : X) :
    u (some x) ∈ cell u σ c ↔ σ x = c := by
  simp [cell]

omit [Fintype C] in
@[simp] lemma root_not_mem (σ : X → C) (c : C) :
    u none ∉ cell u σ c := by simp [cell]

omit [Fintype C] in
lemma cell_ne_root (σ : X → C) (c : C) : cell u σ c ≠ {u none} := by
  intro e
  exact root_not_mem u σ c (e.symm ▸ mem_singleton_self _)

omit [Fintype C] in
lemma cell_injective (hm : 0 < m) (hs : Balanced m σ) :
    Function.Injective (cell u σ) := by
  intro c d e
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < #(slots σ c) by rwa [hs])
  have h : u (some x) ∈ cell u σ d := e ▸ (mem_cell u _ _ x).mpr (mem_slots.mp hx)
  exact (mem_slots.mp hx).symm.trans ((mem_cell u _ _ _).mp h)

lemma parts_card (hm : 0 < m) (hs : Balanced m σ) :
    #(parts u σ) = Fintype.card C + 1 := by
  have hn : ({u none} : Finset E) ∉ univ.image (cell u σ) := by
    intro h
    obtain ⟨c,_,e⟩ := mem_image.mp h
    exact cell_ne_root u σ c e
  rw [parts,card_insert_of_notMem hn,card_image_of_injective _ (cell_injective u hm hs),card_univ]

lemma parts_unique (σ : X → C) (y : E) : ∃! S ∈ parts u σ, y ∈ S := by
  obtain ⟨z,rfl⟩ := u.surjective y
  cases z with
  | none =>
    refine ⟨{u none},by simp,?_⟩
    rintro S ⟨hs,h⟩
    rcases mem_parts.mp hs with e | ⟨c,rfl⟩
    · exact e
    exact (root_not_mem _ _ _ h).elim
  | some x =>
    refine ⟨cell u σ (σ x),⟨mem_parts.mpr (.inr ⟨_,rfl⟩),by simp⟩,?_⟩
    rintro S ⟨hs,h⟩
    rcases mem_parts.mp hs with rfl | ⟨c,rfl⟩
    · simp at h
    rw [(mem_cell _ _ _ _).mp h]

end ValuedHulls
