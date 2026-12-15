import PricedCover.Fibre

/-! Summing fibre collisions away from the origin. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

open scoped Classical

variable {X Y J : Type} [Fintype Y] [DecidableEq Y] [Zero Y]

def collisions (S : Finset X) (f : X → Y) :=
  ∑ y ∈ univ.erase 0, (fibre S f y).card ^ 2

lemma collision_max {S : Finset X} {f : X → Y} {B : ℕ}
    (h : ∀ y ≠ 0, (fibre S f y).card ≤ B) : collisions S f ≤ S.card * B := by
  unfold collisions
  apply le_trans (sum_le_sum (fun y hy =>
    show (fibre S f y).card^2 ≤ (fibre S f y).card * B by
      rw [sq]; exact Nat.mul_le_mul_left _ (h y (mem_erase.mp hy).1)))
  rw [←sum_mul]
  exact Nat.mul_le_mul_right _ ((sum_le_sum_of_subset (subset_univ _)).trans (split_fibres S f).le)

lemma collisions_cover [Fintype J] [DecidableEq X] (S : J → Finset X) (f : X → Y)
    (A : Finset X) (cover : ∀ x ∈ A, ∃ j, x ∈ S j) :
    collisions A f ≤ Fintype.card J * ∑ j, collisions (S j) f := by
  unfold collisions
  rw [sum_comm (s:=univ) (t:=univ.erase 0),mul_sum]
  apply sum_le_sum
  intro y _
  let r := fun j => (fibre (S j) f y).card
  have sub : fibre A f y ⊆ univ.biUnion (fun j => fibre (S j) f y) := by
    intro x hx
    obtain ⟨h,h₀⟩ := mem_filter.mp hx
    obtain ⟨j,hj⟩ := cover x h
    exact mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hj,h₀⟩⟩
  have l : (fibre A f y).card ≤ ∑ j, r j := (card_le_card sub).trans card_biUnion_le
  apply (Nat.pow_le_pow_left l 2).trans
  simpa only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_one]
    using sum_mul_sq_le_sq_mul_sq univ (fun _ : J => 1) r

variable [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [NeZero p] {Q : ℕ} [NeZero Q] (c : (I → V) → ℕ)

theorem one_collision (hp : p.Prime) (hc : ∀ e, c e ≤ m)
    (hk : 2 ≤ Fintype.card I) {r : ℕ} (hr : ∀ b, AddCover c b → r ≤ cost b)
    (a : I → V → ℕ) (ha : ∀ i v, a i v ≤ m) :
    collisions (stratum p m Q a) (tensor (blow Q c)) *
      p^(Q*(2*r + (Fintype.card I - 2))) ≤
      Fintype.card (Data p m I V) * (Fintype.card (Point p m Q I V))^2 := by
  by_cases h : AddCover c a
  · have z : collisions (stratum p m Q a) (tensor (blow Q c)) ≤ 0 := by
      apply le_trans (collision_max (B:=0) ?_) (Nat.mul_zero _).le
      intro y hy
      suffices fibre (stratum p m Q a) (tensor (blow Q c)) y = ∅ by simp [this]
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨u,v⟩ := mem_filter.mp hx
      exact hy (v.symm.trans (tile_silent hp c (stratum_tile hp a ha u) h))
    simp [Nat.eq_zero_of_le_zero z]
  have t := collision_max (S:=stratum p m Q a) (f:=tensor (blow Q c))
    (fun y _ => fibre_bound c hp hc a ha y)
  have u := t.trans (Nat.mul_le_mul_right _ (card_le_card (stratum_tile hp a ha)))
  have e := Nat.pow_le_pow_right hp.pos (Nat.mul_le_mul_left Q (margin c a h hk hr))
  apply (Nat.mul_le_mul u e).trans
  rw [mul_add,pow_add]
  have e₁ := tile_card hp a ha Q
  have e₂ := tile_card hp (cap c a) (cap_bounds c a hc ha) Q
  apply le_of_eq
  calc
    _ = Fintype.card (Data p m I V) *
         ((tiles p m Q a).card * p^(Q*cost a)) *
         ((tiles p m Q (cap c a)).card * p^(Q*cost (cap c a))) := by ring
    _ = _ := by rw [e₁,e₂,mul_assoc,←sq]

theorem thin_collisions (hp : p.Prime) (hc : ∀ e, c e ≤ m)
    (hk : 2 ≤ Fintype.card I) {r : ℕ} (hr : ∀ b, AddCover c b → r ≤ cost b) :
    collisions (univ : Finset (Point p m Q I V)) (tensor (blow Q c)) *
      p^(Q*(2*r + (Fintype.card I - 2))) ≤
      Fintype.card (Labels m I V)^2 *
        (Fintype.card (Data p m I V) * (Fintype.card (Point p m Q I V))^2) := by
  let S := fun a : Labels m I V => stratum p m Q (numbers a)
  have cover (x : Point p m Q I V) (_ : x ∈ univ) : ∃ a, x ∈ S a := by
    obtain ⟨a,h⟩ := gauge_exists hp x
    exact ⟨a,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  apply le_trans (Nat.mul_le_mul_right _ (collisions_cover S (tensor (blow Q c)) univ cover))
  rw [mul_assoc,sum_mul,sq,mul_assoc]
  apply Nat.mul_le_mul_left
  have h := sum_le_sum (s:=univ) (fun a _ => one_collision (Q:=Q) c hp hc hk hr
     (numbers (a : Labels m I V)) (fun i v => Nat.le_of_lt_succ (a i v).isLt))
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] at h
  exact h

end
end PricedCover
