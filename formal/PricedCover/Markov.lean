import PricedCover.Avoid

/-! Choosing generic coefficients subject to one extra average bound. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

lemma small_cost {X : Type} [Fintype X] (f : X → ℕ) (C : ℕ)
    (h : ∑ x, f x ≤ Fintype.card X * C) :
    Nat.card X ≤ 2 * (univ.filter fun x => f x ≤ 2*C).card := by
  classical
  let D := univ.filter fun x => 2*C < f x
  have all := card_filter_add_card_filter_not (s:=univ) (fun x => f x ≤ 2*C)
  simp only [not_le,card_univ] at all
  change _ + D.card = Fintype.card X at all
  rw [Nat.card_eq_fintype_card]
  suffices D.card * 2 ≤ Fintype.card X by omega
  by_contra! bad
  have dn : D.Nonempty := card_pos.mp (by omega)
  have e := sum_lt_sum_of_nonempty (f:=fun _ => 2*C) (g:=f) dn
    (fun x hx => (mem_filter.mp hx).2)
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,←mul_assoc] at e
  exact not_le.mpr e ((sum_le_sum_of_subset (subset_univ D)).trans
    (h.trans (Nat.mul_le_mul_right C bad.le)))

lemma avoid_mass {J X : Type} [Finite J] [AddCommGroup X] [Finite X]
    (L : J → Submodule ℤ X) (G : Finset X) (hG : Nat.card X ≤ 2 * G.card) :
    ∃ x ∈ G, ∀ j, x ∈ L j → Nat.card (X ⧸ L j) ≤ Nat.card J * 2 := by
  classical
  letI := Fintype.ofFinite X
  letI := Fintype.ofFinite J
  let D := univ.filter fun j => Nat.card J * 2 < Nat.card (X ⧸ L j)
  let A := fun j => (L j : Set X).toFinset
  by_contra! n
  have e : G ⊆ D.biUnion A := by
    intro x hx
    obtain ⟨j,hj,gt⟩ := n x hx
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,gt⟩,by simpa [A] using hj⟩
  have dn : D.Nonempty := by
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < G.card from by have := Nat.card_pos (α:=X);omega)
    obtain ⟨j,_,gt⟩ := n x hx
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,gt⟩⟩
  have ub : Nat.card X ≤ 2 * ∑ j ∈ D, (A j).card :=
    hG.trans (Nat.mul_le_mul_left _ ((card_le_card e).trans card_biUnion_le))
  have bad (j : J) (h : j ∈ D) : Nat.card J * 2 * (A j).card < Nat.card X := by
    have q := (mem_filter.mp h).2
    have e₀ : Nat.card X = Nat.card (X ⧸ L j) * Nat.card (L j) :=
      (L j).toAddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    have z : (A j).card = Nat.card (L j) := by
      simp [A,Nat.card_eq_fintype_card]
    rw [z,e₀]
    exact Nat.mul_lt_mul_of_pos_right q Nat.card_pos
  have t := sum_lt_sum_of_nonempty dn bad
  rw [←mul_sum,mul_assoc,sum_const,nsmul_eq_mul,Nat.cast_id] at t
  have dj : D.card ≤ Nat.card J := by
    rw [Nat.card_eq_fintype_card];exact card_le_univ _
  exact not_lt.mpr ((Nat.mul_le_mul_right _ dj).trans (Nat.mul_le_mul_left _ ub)) t

end
end PricedCover
