import ToleranceTrees.Inherit
import ToleranceTrees.Bags

/-! Fix the vertices outside a new bag, and root the scan of the old bags at its attachment. -/
noncomputable section
namespace ToleranceTrees
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {P : Family V} {A x p : Finset V} {t : ℕ}

lemma outside_budget {U : Finset V} (hx : Link x p P) (hu : U ⊆ A ∪ x) :
    fresh U (cover P) {p} ⊆ A \ p := by
  intro v hv
  obtain ⟨hm,hn⟩ := mem_sdiff.mp hv
  obtain ⟨hv',hc⟩ := mem_inter.mp hm
  obtain ⟨y,hy,he⟩ := mem_cover.mp hc
  have hp : v ∉ p := fun e => hn (mem_cover.mpr ⟨_,mem_singleton_self _,e⟩)
  exact mem_sdiff.mpr ⟨(mem_union.mp (hu hv')).resolve_right fun e =>
    hp (hx y hy (mem_inter.mpr ⟨e,he⟩)),hp⟩

lemma rooted_piece (h : Rooted P) (hp : p ∈ P) (hx : Link x p P) (ha : #A ≤ t) :
    Piece (2*t+1) (region t P A (A ∪ x)) := by
  have he : Piece (2*t+1) (region t (insert p P) A (A ∪ x)) := by
    apply force subset_union_left
    intro L U _ hl hu ht hc
    have hm : reject t {p} L := by simpa [reject]
    apply (h p hp).remove (D:=cover P) (fun z hz _ hv => mem_cover.mpr ⟨z,hz,hv⟩) hl hm
    have hb := card_le_card (outside_budget hx hu)
    have hi := card_le_card (show A \ p ⊆ A from sdiff_subset)
    omega
  rwa [insert_eq_of_mem hp] at he

lemma tree_piece
    (h' : P = ∅ ∨ ∃ p ∈ P, Rooted P ∧ Link x p P) (ha : #A ≤ t) :
    Piece (2*t+1) (region t P A (A ∪ x)) := by
  rcases h' with rfl | ⟨p,hp,hr,hx⟩
  · exact finish (by omega)
  exact rooted_piece hr hp hx ha

end ToleranceTrees
