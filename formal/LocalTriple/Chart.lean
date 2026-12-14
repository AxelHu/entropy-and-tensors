import LocalTriple.Foot

/-! # Comparing subgroup counts with the fourth-entry chart -/
namespace LocalTriple
open Subgroup ClassThree
variable {G : Type*} [Group G] [Finite G] (A B C D : Subgroup G)

theorem chart :
    Ing A B C D ↔
    (foot (A ⊓ B) D).ncard * Nat.card (A ⊓ C : Subgroup G) *
      Nat.card (B ⊓ C : Subgroup G) ≤
      (foot A D).ncard * (foot B D).ncard * Nat.card (C ⊓ D : Subgroup G) *
        Nat.card (A ⊓ B ⊓ C : Subgroup G) := by
  unfold Ing
  have pos : 0 < Nat.card (A ⊓ D : Subgroup G) * Nat.card (B ⊓ D : Subgroup G) *
      Nat.card (A ⊓ B ⊓ D : Subgroup G) := by
    exact Nat.mul_pos (Nat.mul_pos Nat.card_pos Nat.card_pos) Nat.card_pos
  rw [←footprint (A ⊓ B) D, ←footprint A D, ←footprint B D]
  conv_rhs => rw [←mul_le_mul_iff_left₀ pos]
  ring_nf

theorem of_chart
    (h : (foot (A ⊓ B) D).ncard * (foot C D).ncard ≤
      (foot A D).ncard * (foot B D).ncard) : Ing A B C D := by
  apply (chart A B C D).mpr
  have c := product_bound (U:=C) (X:=A ⊓ C) (Y:=B ⊓ C) inf_le_right inf_le_right
  rw [show A ⊓ C ⊓ (B ⊓ C) = A ⊓ B ⊓ C by simp [inf_left_comm,inf_comm],←footprint C D] at c
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left _ c).trans
  simp only [←mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)

lemma swap (h : Ing B A C D) : Ing A B C D := by
  rw [ing_iff,←swap₁]
  exact (ing_iff _ _ _ _).mp h

lemma cmp (le : A ⊓ C ≤ B ⊓ C) : Ing A B C D := by
  apply ingleton_of_pair
  right;left
  intro g hg
  have l : A ⊓ C ≤ A ⊓ B := le_inf inf_le_left (le.trans inf_le_left)
  rw [sup_eq_left.mpr l] at hg
  exact ⟨⟨g,hg⟩,1,by simp⟩

theorem if_two (ha : Nat.card (A ⊓ C : Subgroup G) = 2)
    (hb : Nat.card (B ⊓ C : Subgroup G) = 2)
    (u : (foot (A ⊓ B) D).ncard < (foot A D).ncard)
    (v : (foot (A ⊓ B) D).ncard < (foot B D).ncard) : Ing A B C D := by
  apply (chart A B C D).mpr
  rw [ha,hb]
  have quad (x : ℕ) : x*2*2 ≤ (x+1)*(x+1) := by rcases x with _|x <;> nlinarith
  calc
    _ ≤ _ := quad _
    _ ≤ _ * _ := Nat.mul_le_mul u v
    _ ≤ _ := Nat.le_mul_of_pos_right _ Nat.card_pos
      |>.trans (Nat.le_mul_of_pos_right _ Nat.card_pos)

theorem proper_chart (h : ¬ Ing A B C D) :
    (foot (A ⊓ B) D).ncard < (foot A D).ncard := by
  refine Set.ncard_lt_ncard ⟨foot_mono inf_le_left D,fun le => h ?_⟩
  apply ingleton_of_pair
  right;right
  intro a ha
  have h₁ : a ∈ A := (show (A ⊓ B) ⊔ (A ⊓ D) ≤ A from sup_le inf_le_left inf_le_left) ha
  obtain ⟨x,hx,he⟩ := le ⟨a,h₁,rfl⟩
  have hd : x⁻¹*a ∈ D := QuotientGroup.eq.mp he
  exact ⟨⟨x,hx⟩,⟨(x⁻¹*a)⁻¹,A.inv_mem (A.mul_mem (A.inv_mem hx.1) h₁),
    D.inv_mem hd⟩,by simp⟩

theorem exclude_two (ha : Nat.card (A ⊓ C : Subgroup G) = 2)
    (hb : Nat.card (B ⊓ C : Subgroup G) = 2) : Ing A B C D := by
  by_contra h
  have v := proper_chart B A C D (mt (swap A B C D) h)
  rw [inf_comm B A] at v
  exact h (if_two A B C D ha hb (proper_chart A B C D h) v)

end LocalTriple
