import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-! Quantitative escape from a common fixed point, also at infinity. -/
noncomputable section
namespace SlowDirection
open Finset
open scoped Classical

variable {ι : Type*}

/-- The lower bound does not use a compactness restriction on the starting abscissa. -/
theorem escape_pair (a u : ι → ℝ)
    (h : ∃ i, a i ≠ 1) (hf : ∀ p : ℝ, ∃ i, u i + a i*p ≠ p) :
    ∃ m : ℝ, 0 < m ∧ ∀ x z : ℝ, 1 ≤ |x|+|z| →
     ∃ i, m ≤ |u i*z + a i*x - x| := by
  obtain ⟨i,hi⟩ := h
  have hi' : a i - 1 ≠ 0 := sub_ne_zero.mpr hi
  obtain ⟨k,hk⟩ := hf (-(u i)/(a i - 1))
  let D := (a i-1)*u k - (a k-1)*u i
  have hd : 0 < |D| := by
    apply abs_pos.mpr
    intro hz
    apply hk
    field_simp
    unfold D at hz
    linear_combination hz
  let B := 1+|u i|+|u k|+|a i-1|+|a k-1|
  have hb : 0 < B := by unfold B; positivity
  refine ⟨|D|/B,div_pos hd hb,?_⟩
  intro x z hnorm
  let f := fun j => u j*z + a j*x - x
  have hx : |D| * |x| ≤ |u k| *|f i| + |u i| *|f k| := by
    rw [← abs_mul,show D*x = u k*f i-u i*f k by unfold D f; ring]
    simpa only [abs_mul] using abs_sub (u k*f i) (u i*f k)
  have hz : |D| * |z| ≤ |a i-1| *|f k| + |a k-1| *|f i| := by
    rw [← abs_mul,show D*z = (a i-1)*f k - (a k-1)*f i by unfold D f; ring]
    simpa only [abs_mul] using abs_sub ((a i-1)*f k) ((a k-1)*f i)
  obtain ⟨j,hij,hkj⟩ : ∃ j, |f i| ≤ |f j| ∧ |f k| ≤ |f j| := by
    rcases le_total |f i| |f k| with hik|hki
    · exact ⟨k,hik,le_rfl⟩
    · exact ⟨i,le_rfl,hki⟩
  refine ⟨j,(div_le_iff₀ hb).mpr ?_⟩
  change |D| ≤ |f j| *B
  unfold B
  linarith [mul_le_mul_of_nonneg_left hnorm hd.le, abs_nonneg (f j),
    mul_le_mul_of_nonneg_left hij (abs_nonneg (u k)),
    mul_le_mul_of_nonneg_left hkj (abs_nonneg (u i)),
    mul_le_mul_of_nonneg_left hkj (abs_nonneg (a i-1)),
    mul_le_mul_of_nonneg_left hij (abs_nonneg (a k-1))]

end SlowDirection
