import PricedCover.Conversion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! One countdown step. Drop a unit in one slot and charge a unit
to every live vertex, with a potential indexed by the remaining quotas. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {m : ℕ} {I V : Type}

variable [Fintype I] [DecidableEq I] [Fintype V]

def pay (h : I → V → ℕ) (t : I → ℕ) (i : I) : ℚ :=
  (∑ v, h i v : ℕ) / ((t i : ℚ)+1)

def pot (h : I → V → ℕ) (t : I → ℕ) : ℚ := ∑ i, pay h t i

def tick (t : I → ℕ) (i : I) := update t i (t i - 1)

omit [Fintype I] [DecidableEq I] in
lemma active_le (h : I → V → ℕ) (i : I) : active h i ≤ ∑ v, h i v :=
  sum_le_sum fun _ _ => mark_le _

lemma quota_step (h : I → V → ℕ) (t : I → ℕ) {i : I} (hi : 0 < t i) :
    t i * (pot h t - pot (residual h {i}) (tick t i)) =
      (active h i : ℚ) - pay h t i := by
  unfold pot
  rw [←sum_erase_add _ _ (mem_univ i),←sum_erase_add univ
    (pay (residual h {i}) (tick t i)) (mem_univ i)]
  have e : ∑ j ∈ univ.erase i, pay (residual h {i}) (tick t i) j =
      ∑ j ∈ univ.erase i, pay h t j := by
    apply sum_congr rfl
    intro j hj
    have ne := (mem_erase.mp hj).1
    simp [pay,tick,residual,ne]
  rw [e,add_sub_add_left_eq_sub]
  have u : (∑ v, residual h {i} i v) + active h i = ∑ v, h i v := by
    unfold active
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro v _
    simp only [residual,mem_singleton,if_pos]
    exact Nat.sub_add_cancel (mark_le _)
  have e₀ : 0 < (t i : ℚ) := by exact_mod_cast hi
  have e₁ : 0 < (t i : ℚ)+1 := by positivity
  unfold pay
  rw [←u,tick,update_self,Nat.cast_sub hi,Nat.cast_one,sub_add_cancel,Nat.cast_add]
  field_simp
  ring

lemma countdown (h : I → V → ℕ) (t : I → ℕ)
    (hm : 0 < m) (s : ∑ i, t i = m) :
    ∃ i, 0 < t i ∧ (∑ j, (active h j : ℚ)) +
       m * pot (residual h {i}) (tick t i) ≤ ((m : ℚ)+1) * pot h t := by
  by_contra! a
  have strict (i : I) (e : 0 < t i) :
      m * ((active h i : ℚ) - pay h t i) <
      t i * ((∑ j, (active h j : ℚ)) - pot h t) := by
    rw [←quota_step h t e]
    have u := mul_lt_mul_of_pos_left (a i e) (show 0 < (t i : ℚ) by exact_mod_cast e)
    linarith
  obtain ⟨i,hi⟩ : ∃ i, 0 < t i := by
    by_contra! g
    obtain rfl := s.symm
    exact not_lt.mpr (sum_nonpos (fun j _ => g j)) hm
  have b : ∑ i, m * ((active h i : ℚ) - pay h t i) <
      ∑ i, t i * ((∑ j, (active h j : ℚ)) - pot h t) := by
    apply sum_lt_sum _ ⟨i,mem_univ _,strict i hi⟩
    intro j _
    rcases Nat.eq_zero_or_pos (t j) with z|pos
    · simp only [pay,z,Nat.cast_zero,zero_add,div_one,zero_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (sub_nonpos.mpr (by exact_mod_cast active_le h j))
    exact (strict j pos).le
  rw [←mul_sum,←sum_mul,←Nat.cast_sum,s,sum_sub_distrib] at b
  exact lt_irrefl _ b

end
end PricedCover
