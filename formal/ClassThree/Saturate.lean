import ClassThree.Score

/-! # Passing to a quotient when a subgroup contains a normal subgroup -/
namespace ClassThree
open Subgroup
variable {G : Type*} [Group G] [Finite G] {A B C D N : Subgroup G} [N.Normal]

theorem growAC (A B D : Subgroup G) (h : N ≤ C) :
    score A B C D ≤ score (A ⊔ N) B C D := by
  have u := fullGain A h
  have e : A ≤ A ⊔ N := le_sup_left
  have l := gain C (inf_le_inf_right B e)
  have m := gain B (inf_le_inf_right D e)
  rw [inf_right_comm A D B,inf_right_comm (A ⊔ N) D B] at m
  unfold score
  linarith only [u,l,m]

theorem growAB (A C D : Subgroup G) (h : N ≤ B) :
    score A B C D ≤ score (A ⊔ N) B C D := by
  have e : A ≤ A ⊔ N := le_sup_left
  have l := gain B (inf_le_inf_right C e)
  have m := gain B (inf_le_inf_right D e)
  rw [inf_right_comm A C B,inf_right_comm (A ⊔ N) C B] at l
  rw [inf_right_comm A D B,inf_right_comm (A ⊔ N) D B] at m
  unfold score
  linarith only [fullGain A h,l,m]

theorem growC (C D : Subgroup G) (h : N ≤ A) (k : N ≤ B) :
    score A B C D ≤ score A B (C ⊔ N) D := by
  have e : C ≤ C ⊔ N := le_sup_left
  have l := gain (A ⊓ B) e
  rw [inf_comm C,inf_comm (C ⊔ N)] at l
  have m := fullGain C h
  rw [inf_comm (C ⊔ N),inf_comm C] at m
  have n := fullGain C k
  rw [inf_comm (C ⊔ N),inf_comm C] at n
  unfold score
  linarith only [l,m,n,gain D e]

theorem growB (B C D : Subgroup G) (h : N ≤ A) :
    score A B C D ≤ score A (B ⊔ N) C D := by
  rw [←swap₁,←swap₁ A (B ⊔ N)]
  exact growAB B C D h

theorem growD (C D : Subgroup G) (h : N ≤ A) (k : N ≤ B) :
    score A B C D ≤ score A B C (D ⊔ N) := by
  rw [←swap₂,←swap₂ A B C (D ⊔ N)]
  exact growC D C h k

theorem saturate (h : N ≤ A ∨ N ≤ B ∨ N ≤ C ∨ N ≤ D) :
    score A B C D ≤ score (A ⊔ N) (B ⊔ N) (C ⊔ N) (D ⊔ N) := by
  refine le_trans ?_ ((growC C D le_sup_right le_sup_right).trans
    (growD _ _ le_sup_right le_sup_right))
  rcases h with h|h|h|h
  · rw [sup_eq_left.mpr h]
    exact growB B C D h
  · rw [sup_eq_left.mpr h]
    exact growAB A C D h
  · exact (growAC A B D h).trans (growB _ _ _ le_sup_right)
  · rw [← swap₂, ← swap₂ (A ⊔ N) (B ⊔ N) C D]
    exact (growAC A B C h).trans (growB _ _ _ le_sup_right)

theorem qscore (a : N ≤ A) (b : N ≤ B) (c : N ≤ C) (d : N ≤ D) :
    let q := QuotientGroup.mk' N
    score (A.map q) (B.map q) (C.map q) (D.map q) = score A B C D := by
  intro q
  have eq {X : Subgroup G} (h : N ≤ X) : wt (X.map q) = wt X - wt N := by
    unfold wt
    rw [← image_card h, Nat.cast_mul, Real.log_mul (pos _).ne' (pos _).ne',add_sub_cancel_right]
  have meet {X Y : Subgroup G} (h : N ≤ X) (k : N ≤ Y) :
      X.map q ⊓ Y.map q = (X ⊓ Y).map q := by
    apply Subgroup.comap_injective (QuotientGroup.mk'_surjective N)
    have m : N ≤ X ⊓ Y := le_inf h k
    rw [comap_inf,comap_map_eq,comap_map_eq,comap_map_eq]
    simp [sup_eq_left.mpr h, sup_eq_left.mpr k, sup_eq_left.mpr m]
  unfold score
  rw [meet a b,meet a c,meet a d,meet b c,meet b d,meet c d,
      meet (le_inf a b) c,meet (le_inf a b) d]
  rw [eq (le_inf a b),eq (le_inf a c),eq (le_inf a d),eq (le_inf b c),eq (le_inf b d),
      eq a,eq b,eq (le_inf c d),eq (le_inf (le_inf a b) c),eq (le_inf (le_inf a b) d)]
  ring

end ClassThree
