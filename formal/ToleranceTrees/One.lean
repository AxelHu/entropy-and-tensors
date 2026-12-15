import ToleranceTrees.Tolerance

/-! The full d = 1 case of the Kim–Lew collapsibility question. -/
noncomputable section
namespace ToleranceTrees
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] [Fintype V]
  {P K : Family V}

lemma Tree.pieces (h : Tree P) (t : ℕ) :
    Piece (2*t+1) (tolerance t (nerve P)) := by
  have he : Piece (2*t+1) (tolerance t (nerve (∅ : Family V))) := by
    have h' : tolerance t (nerve (∅ : Family V)) = ∅ := by ext; simp
    rw [h']
    exact .empty
  induction h with
  | empty => exact he
  | single x =>
    have h' := add_piece (x:=x) he (.inl rfl)
    rwa [insert_empty] at h'
  | @add P x p h hp hx ih => exact add_piece ih (.inr ⟨p,hp,h.rooted,hx⟩)

theorem one_tolerance (t : ℕ) (hk : Closed K) (h : Collapses 1 K) :
    Closed (tolerance t K) ∧ Collapses (2*t+1) (tolerance t K) := by
  obtain ⟨P,hP,rfl⟩ := one_bags h hk
  exact ⟨hk.tolerance t,(hP.pieces t).ends⟩

#print axioms one_tolerance

end ToleranceTrees
