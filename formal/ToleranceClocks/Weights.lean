import ToleranceClocks.Copies
import ToleranceClocks.Diagonal
import ToleranceClocks.Transfer
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Parallel expansion and group contraction implement arbitrary nonnegative integer deletion costs. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {V : Type} [DecidableEq V] [Fintype V] {K : Family V} {d : ℕ}

def weighted (w : V → ℕ) (t : ℕ) (K : Family V) :=
  univ.filter fun S => ∃ U ∈ K, U ⊆ S ∧ ∑ i ∈ S \ U, w i ≤ t

def forget (w : V → ℕ) (z : Σ i, Fin (w i)) : V := z.1

lemma length_bill (w : V → ℕ) (A : Finset V) :
    #(liftSet (forget w) A) = ∑ i ∈ A, w i := by
  have e : liftSet (forget w) A = A.sigma (fun i => (univ : Finset (Fin (w i)))) := by
    ext z
    simp [forget]
  rw [e,card_sigma]
  simp

lemma weighted_eq (hk : Closed K) (w : V → ℕ) (t : ℕ) :
    weighted w t K = groupBy (forget w) (tolerance t (copies (forget w) K)) := by
  let f := forget w
  ext S
  rw [weighted,mem_filter,group_mem,mem_tolerance]
  constructor
  · rintro ⟨_,U,hu,hs,ht⟩
    refine ⟨liftSet f U,copies_mem.mpr (hk ?_ hu),lift_mono _ hs,?_⟩
    · intro i hi
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
      exact lift_mem.mp hz
    have e : liftSet f S \ liftSet f U = liftSet f (S \ U) := by ext; simp
    rw [← length_bill] at ht
    exact (congrArg card e).le.trans ht
  rintro ⟨T,ht,hs,h⟩
  refine ⟨mem_univ _,T.image f,copies_mem.mp ht,?_,?_⟩
  · intro i hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hi
    exact lift_mem.mp (hs hz)
  rw [← length_bill]
  apply le_trans (card_le_card ?_) h
  intro z hz
  obtain ⟨h1,h2⟩ := mem_sdiff.mp (lift_mem.mp hz)
  exact mem_sdiff.mpr ⟨lift_mem.mpr h1,fun e => h2 (mem_image_of_mem f e)⟩

theorem weighted_transfer (h : Presented K d) (w : V → ℕ) (t : ℕ) :
    Presented (weighted w t K) (eta (d+1) (t+1) - 1) := by
  have hk : Closed K := by obtain ⟨_,hh⟩ := h; exact hh.closed
  rw [weighted_eq hk]
  exact diagonal (transfer (parallel h _) t) _

#print axioms weighted_transfer

end ToleranceClocks
