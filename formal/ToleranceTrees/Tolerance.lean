import ToleranceTrees.Pieces

/-! The tolerance complex on a fixed finite ground set. The ground set may have unused labels. -/
noncomputable section
namespace ToleranceTrees
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V]

def tolerance (t : ℕ) (K : Family V) :=
  univ.filter fun S : Finset V => ∃ U ∈ K, U ⊆ S ∧ #(S \ U) ≤ t

variable {P K : Family V} {x U S : Finset V} {t : ℕ}

@[simp] lemma mem_tolerance :
    S ∈ tolerance t K ↔ ∃ U ∈ K, U ⊆ S ∧ #(S \ U) ≤ t := by simp [tolerance]

lemma Closed.tolerance (hk : Closed K) (t : ℕ) : Closed (tolerance t K) := by
  intro S T hs ht
  obtain ⟨U,hu,_,hb⟩ := mem_tolerance.mp ht
  refine mem_tolerance.mpr ⟨S ∩ U,hk inter_subset_right hu,inter_subset_left,?_⟩
  apply le_trans (card_le_card ?_) hb
  intro v hv
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hv
  exact mem_sdiff.mpr ⟨hs hm,fun h => hn (mem_inter.mpr ⟨hm,h⟩)⟩

lemma witness : S ∈ tolerance t (nerve P) ↔ ∃ y ∈ P, #(S \ y) ≤ t := by
  rw [mem_tolerance]
  constructor
  · rintro ⟨U,hu,_,ht⟩
    obtain ⟨y,hy,h⟩ := mem_nerve.mp hu
    exact ⟨y,hy,(card_le_card (sdiff_subset_sdiff Subset.rfl h)).trans ht⟩
  rintro ⟨y,hy,h⟩
  refine ⟨S ∩ y,mem_nerve.mpr ⟨y,hy,inter_subset_right⟩,inter_subset_left,?_⟩
  apply le_trans (card_le_card ?_) h
  intro v hv
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hv
  exact mem_sdiff.mpr ⟨hm,fun h => hn (mem_inter.mpr ⟨hm,h⟩)⟩

lemma add_bag (t : ℕ) (P : Family V) (x : Finset V) :
    tolerance t (nerve (insert x P)) = fresh_faces t P x ∪ tolerance t (nerve P) := by
  ext S
  have hr : reject t P S ↔ ¬ ∃ y ∈ P, #(S \ y) ≤ t := by simp [reject]
  rw [witness,mem_union,mem_fresh_faces,witness,hr]
  simp only [exists_mem_insert]
  tauto

lemma add_piece (h : Piece (2*t+1) (tolerance t (nerve P)))
    (hx : P = ∅ ∨ ∃ p ∈ P, Rooted P ∧ Link x p P) :
    Piece (2*t+1) (tolerance t (nerve (insert x P))) := by
  rw [add_bag]
  apply (fresh_piece x t hx).join h
  intro S hs T ht he
  obtain ⟨y,hy,hy'⟩ := witness.mp ht
  exact (Nat.not_lt_of_le hy') (((mem_fresh_faces.mp hs).2.mono he) y hy)

end ToleranceTrees
