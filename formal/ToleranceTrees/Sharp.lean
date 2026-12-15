import ToleranceTrees.Two

/-! The constant is sharp for every tolerance, even with two disjoint bags. -/
noncomputable section
namespace ToleranceTrees
open Finset
open scoped Classical

theorem sharp (t : ℕ) :
    ∃ K : Family (Bool × Fin (t+1)), Closed K ∧ Collapses 1 K ∧
      ¬Collapses (2*t) (tolerance t K) := by
  let V := Bool × Fin (t+1)
  let A : Finset V := {true} ×ˢ (univ : Finset (Fin (t+1)))
  let B : Finset V := {false} ×ˢ (univ : Finset (Fin (t+1)))
  have hc (x : V) : x ∈ A ∨ x ∈ B := by
    obtain ⟨b,z⟩ := x
    cases b <;> simp [A,B]
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    have ht : x.1 = true := mem_singleton.mp (mem_product.mp hx).1
    have hf : x.1 = false := mem_singleton.mp (mem_product.mp hy).1
    cases ht.symm.trans hf
  have he : A.powerset ∪ B.powerset = nerve {A,B} := by ext; simp
  refine ⟨_,pair_closed A B,disjoint_pair hd,?_⟩
  rw [he]
  apply no_start
  · rw [witness]
    rintro ⟨y,hy,h⟩
    have hm : #y = t+1 := by
      rcases mem_insert.mp hy with rfl | h'
      · simp [A]
      rw [mem_singleton.mp h']
      simp [B]
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at h
    omega
  intro S hs
  rw [witness]
  by_cases ha : #(S \ A) ≤ t
  · exact ⟨A,by simp,ha⟩
  have hx : S \ B ⊆ S ∩ A := by
    intro v hv
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
    exact mem_inter.mpr ⟨hv,(hc v).resolve_right hn⟩
  refine ⟨B,by simp,(card_le_card hx).trans ?_⟩
  have he' := card_sdiff_add_card_inter S A
  omega

#print axioms sharp

end ToleranceTrees
