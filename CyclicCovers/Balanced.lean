import CyclicCovers.Moment
import Mathlib.Algebra.Group.Fin.Basic

/-! Equalize all marginal costs by cyclically permuting the two nearest
integral highest weights. No random choices are needed in the proof. -/
namespace CyclicCovers
open Finset

variable {d m : ℕ} {V : Type*} [Fintype V]

def level (d m : ℕ) := 2*m/d + 1

theorem level_bounds (hd : 2 ≤ d) (m : ℕ) :
    0 < level d m ∧ level d m ≤ m+1 ∧ 2*m < d * level d m := by
  have h := Nat.mod_add_div (2*m) d
  have hr := Nat.mod_lt (2*m) (show 0 < d by omega)
  unfold level
  refine ⟨Nat.succ_pos _,Nat.succ_le_succ ?_,?_⟩ <;>
    nlinarith [Nat.mul_le_mul_right (2*m / d) hd, Nat.zero_le (2*m % d)]

theorem balanced (hd : 2 ≤ d) (m : ℕ) :
    ∃ l : Vec (Fin d), Admissible l m ∧
      ∀ i, l i = (level d m : ℤ) ∨ l i = (level d m : ℤ)-1 := by
  let r := 2*m % d
  let q := 2*m / d
  have hr : r < d := Nat.mod_lt _ (by omega)
  have eq : r + d*q = 2*m := Nat.mod_add_div _ _
  have hq : q ≤ m := by nlinarith
  obtain ⟨T,_,hT⟩ := exists_subset_card_eq
    (by simpa using hr.le : r ≤ (univ : Finset (Fin d)).card)
  let l : Vec (Fin d) := fun i => (q:ℤ) + if i ∈ T then 1 else 0
  refine ⟨l,⟨?_,?_⟩,?_⟩
  · intro i
    by_cases hi : i ∈ T
    · have hT' := card_pos.mpr ⟨i,hi⟩
      have he : q < m := by nlinarith
      simp only [l, if_pos hi]
      exact ⟨by positivity, by exact_mod_cast Nat.succ_le_iff.mpr he⟩
    · simp [l,hi,hq]
  · simp only [l,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      sum_boole,filter_mem_eq_inter,univ_inter,hT]
    exact_mod_cast (show d*q+r=2*m by omega)
  · intro i
    change (q:ℤ) + (if i ∈ T then 1 else 0) = ((q+1:ℕ):ℤ) ∨
      (q:ℤ) + (if i ∈ T then 1 else 0) = ((q+1:ℕ):ℤ)-1
    split <;> omega

theorem averaged {w : Fin d → V → ℕ} {C : ℤ} (hd : 2 ≤ d)
    (hb : Bound w m C) :
    (d:ℤ)*level d m*(level d m+1:ℤ)*C ≤
      2*((d:ℤ)*level d m-m)*(∑ i, ∑ v, (w i v:ℤ)) := by
  letI : NeZero d := ⟨by omega⟩
  let L : ℤ := level d m
  have hp : 0 < L := by unfold L; exact_mod_cast (level_bounds hd m).1
  obtain ⟨l,hl,hk⟩ := balanced hd m
  have hh (j : Fin d) : Admissible (fun i => l (i+j)) m :=
    ⟨fun i => hl.1 _, (Equiv.sum_comp (Equiv.addRight j) l).trans hl.2⟩
  have ht := sum_le_sum (s := univ) fun j _ => coupled_bound hb (hh j) hp (fun i => hk _)
  have hs (i : Fin d) : ∑ j, (2*L - l (i+j)) = 2*((d:ℤ)*L-m) := by
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      show ∑ j, l (i+j) = _ from (Equiv.sum_comp (Equiv.addLeft i) l).trans hl.2]
    ring
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_comm] at ht
  simp_rw [← sum_mul,hs] at ht
  rw [← mul_sum] at ht
  exact le_trans (by dsimp only [L]; exact le_of_eq (by ring)) ht

end CyclicCovers
