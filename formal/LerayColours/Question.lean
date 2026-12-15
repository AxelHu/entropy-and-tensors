import LerayColours.Links

/-! The bound of Question 6.2, without a componentwise linearity hypothesis. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {k : Type*} [Field k]
  {K : Family (V ⊕ W)} {d : ℕ} {T : Finset V} {X : Finset W}

namespace Links

theorem question [Fintype V] [Fintype W] (h : Lower K) (hr : Regular k K d)
    (ht : T.map tag ∉ K) (hne : T.Nonempty) :
    Lower (common K T) ∧ Regular k (common K T) (#T * (d+1-#T)) := by
  refine ⟨lower h T,?_⟩
  intro X a n hn
  let c := chart (W:=W) T
  let b : Arrow (V ⊕ W) k := Arrow.ordinary
  have hs : T.map tag ⊆ c.lift X := subset_union_right
  have he : #c.B = #T := card_map tag
  have hh : #(T.map (tag (W:=W))) * (d+2) <
      n + #c.B + #(T.map (tag (W:=W))) * #(T.map (tag (W:=W))) := by
    have hl : #T * (d+1) ≤ #T * (d+1-#T) + #T * #T := by
      rw [←mul_add]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [card_map,he,show #T*(d+2) = #T*(d+1) + #T by ring]
    omega
  have hv := marked_van h hr hs hne.map hh b
  rw [marked_eq h ht X] at hv
  exact (c.down b hv).change a

#print axioms question

end Links

end LerayColours
