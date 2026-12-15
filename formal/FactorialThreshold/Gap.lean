import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

noncomputable section
namespace FactorialThreshold
variable {h : ℕ}

variable {d r : ℕ}

lemma gap (hd : d < r) (h : ℕ) :
    r * d.choose (h+1) ≤ (d-h)*r.choose (h+1) := by
  obtain _ | r := r
  · omega
  apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos h)
  rw [mul_assoc, Nat.choose_succ_right_eq, mul_assoc (d-h), ← Nat.add_one_mul_choose_eq]
  calc
    _ = (d-h)*((r+1)*d.choose h) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (by omega)))

lemma loose_gap (hd : d ≤ r) (h : ℕ) :
    r * d.choose (h+1) ≤ d*r.choose (h+1) := by
  rcases hd.eq_or_lt with he|he
  · rw [he]
  exact (gap he h).trans (Nat.mul_le_mul_right _ (Nat.sub_le ..))

lemma full_gap (hd : d < r) (hlo : h ≤ d) :
    r * d.choose (h+1) + h*r.choose (h+1) ≤ d*r.choose (h+1) := by
  have := Nat.add_le_add_right (gap hd h) (h*r.choose (h+1))
  rwa [←add_mul, Nat.sub_add_cancel hlo] at this

lemma step_gap (hd : d < r) (hlo : 0 < d) (hh : 0 < h) :
    r * d.choose (h+1) + r.choose (h+1) ≤ d*r.choose (h+1) := by
  have := Nat.add_le_add_right (gap hd h) (r.choose (h+1))
  refine this.trans ?_
  rw [← Nat.succ_mul]
  exact Nat.mul_le_mul_right _ (by omega)


end FactorialThreshold
end
