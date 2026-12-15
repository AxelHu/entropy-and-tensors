import PricedCover.Volume

/-! Prices forced in a fibre. Correcting in any single slot is enough
to meet every additive demand. For a nonzero fibre all slots must gain. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

open scoped Classical
variable [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]

def leftOver (c : (I → V) → ℕ) (a : I → V → ℕ) (i : I) (e : I → V) :=
  c e - ∑ j ∈ univ.erase i, a j (e j)

def cap (c : (I → V) → ℕ) (a : I → V → ℕ) (i : I) (v : V) :=
  max (a i v) ((univ.filter fun e : I → V => e i = v).sup (leftOver c a i))

variable (c : (I → V) → ℕ) (a : I → V → ℕ)

lemma cap_bounds (hc : ∀ e, c e ≤ m) (ha : ∀ i v, a i v ≤ m) :
    ∀ i v, cap c a i v ≤ m := by
  intro i v
  apply max_le (ha i v)
  exact Finset.sup_le fun e _ => (Nat.sub_le _ _).trans (hc e)

lemma covered_one (i : I) : AddCover c (update a i (cap c a i)) := by
  intro e
  have t : leftOver c a i e ≤ cap c a i (e i) :=
    le_max_of_le_right (le_sup (f:=leftOver c a i) (mem_filter.mpr ⟨mem_univ _,rfl⟩))
  rw [←sum_erase_add _ _ (mem_univ i),update_self]
  have h : (∑ j ∈ univ.erase i, update a i (cap c a i) j (e j)) =
      ∑ j ∈ univ.erase i, a j (e j) :=
    sum_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  rw [h];unfold leftOver at t;omega

def rise (i : I) := ∑ v, (cap c a i v - a i v)

lemma slot_rise (i : I) :
    cost (update a i (cap c a i)) = cost a + rise c a i := by
  unfold cost rise
  rw [←sum_erase_add _ _ (mem_univ i),←sum_erase_add univ (fun j => ∑ v, a j v) (mem_univ i),
    update_self,add_assoc,←sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  exact sum_congr rfl fun v _ => (Nat.add_sub_of_le (le_max_left _ _)).symm

lemma all_rise : cost (cap c a) = cost a + ∑ i, rise c a i := by
  unfold cost rise
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [←sum_add_distrib]
  exact sum_congr rfl fun v _ => (Nat.add_sub_of_le (le_max_left _ _)).symm

lemma rise_pos (bad : ¬ AddCover c a) (i : I) : 1 ≤ rise c a i := by
  by_contra! t
  have e : cap c a i = a i := by
    funext v
    have h : cap c a i v - a i v ≤ rise c a i :=
      single_le_sum (f:=fun u => cap c a i u - a i u) (fun _ _ => Nat.zero_le _) (mem_univ v)
    exact le_antisymm (Nat.sub_eq_zero_iff_le.mp (by omega)) (le_max_left _ _)
  have h := covered_one c a i
  rw [e,update_eq_self] at h
  exact bad h

theorem margin (bad : ¬ AddCover c a) (hk : 2 ≤ Fintype.card I)
    {r : ℕ} (hr : ∀ b, AddCover c b → r ≤ cost b) :
    2*r + (Fintype.card I - 2) ≤ cost a + cost (cap c a) := by
  have t : Fintype.card I * (r - cost a - 1) + Fintype.card I ≤
      ∑ i, rise c a i := by
    have t₀ : (∑ _ : I, (r - cost a - 1 + 1)) ≤ ∑ i, rise c a i := by
      apply sum_le_sum
      intro i _
      have h := hr _ (covered_one c a i)
      rw [slot_rise] at h
      have := rise_pos c a bad i
      omega
    simpa only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,mul_add,mul_one] using t₀
  rw [all_rise]
  have := Nat.mul_le_mul_right (r - cost a - 1) hk
  omega

end
end PricedCover
