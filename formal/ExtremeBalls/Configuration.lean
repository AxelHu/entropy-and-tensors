import ExtremeBalls.Repair

/-! The finite geometric construction uses exactly n+b−1 dimensions, with n+k anchors and b private labels per n-subset. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical RealInnerProductSpace

variable {W E : Type} [Dist E]

def Attains (p : W → E) (r : ℝ) (k : ℕ) :=
  ∃ D : Finset W, #D = k ∧ ∃ x : E, ∀ z, z ∉ D → dist (p z) x ^ 2 ≤ r

def count (n k b : ℕ) := n+k + (n+k).choose k * b
abbrev Ambient (n b : ℕ) := Space (Fin (n+b-1))

theorem configuration {n k b : ℕ} (hn : 2 ≤ n) (hk : 0 < k) (hb : k+1 ≤ b) :
    ∃ (W : Type) (_ : Fintype W) (p : W → Ambient n b) (r : ℝ),
      Fintype.card W = count n k b ∧ 0 < r ∧ Exact p r k ∧ Attains p r k := by
  have hs : n+k ≤ #(@univ (Fin (n+b-1)) _) := by rw [card_univ,Fintype.card_fin]; omega
  obtain ⟨A,_,_,ha⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) hs
  obtain ⟨s⟩ := scale_exists hn
  have ht : n < Fintype.card (Fin (n+b-1)) := by rw [Fintype.card_fin]; omega
  refine ⟨Label A n,inferInstance,s.loc A,s.rho,?_,s.pos,s.extreme (by omega) ha ht,
    s.reaches ha ht⟩
  rw [label_count,ha,Fintype.card_fin,count,
    show n+b-1-n+1 = b by omega,Nat.choose_symm_add]

#print axioms configuration

end ExtremeBalls
