import NeumannGap.Flow
import NeumannGap.Cubic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-! Cumulative transport gives a binomial lower bound for near-tilings. -/
namespace NeumannGap
open Finset

def weight (c : ℕ) (r : ℝ) (i : ℕ) := c * (r ^ i * (c.choose i : ℝ))

lemma weight_next (c : ℕ) (r : ℝ) (i : ℕ) :
    (i+1 : ℝ) * weight c r (i+1) = r * ((c-i : ℕ) : ℝ) * weight c r i := by
  have h : (c.choose (i+1) : ℝ) * (i+1) = (c.choose i : ℝ) * ((c-i : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq c i
  unfold weight
  calc
    _ = c * (r^(i+1) * ((c.choose (i+1) : ℝ) * (i+1))) := by ring
    _ = _ := by rw [h]; ring

lemma levels (M N : ℕ → ℕ) (b c : ℕ) (r : ℝ) (ho : c ≤ b) (hc : 2 ≤ c)
    (hr : 1 ≤ r) (hrb : c*r^2 = (b:ℝ))
    (first : b*c ≤ N 1)
    (step₀ : ∀ i, b * (c-i) * M i ≤ c * (i+1) * N (i+1))
    (step₁ : ∀ i, c * (b-i) * N i ≤ b * (i+1) * M (i+1)) :
    ∀ i : ℕ, 1 ≤ i → i ≤ c → weight c r i ≤ M i ∨ r * weight c r i ≤ N i := by
  have cp : (0:ℝ) < c := by exact_mod_cast show 0 < c by omega
  have bp : (0:ℝ) < b := by exact_mod_cast show 0 < b by omega
  have rp : 0 < r := by linarith
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro _
    right
    have h : (b:ℝ) * c ≤ N 1 := by exact_mod_cast first
    apply le_trans _ h
    rw [← hrb, weight, Nat.choose_one_right]
    exact le_of_eq (by ring)
  | succ i h ih =>
    intro hi
    rcases ih (by omega) with m|n
    · right
      apply le_of_mul_le_mul_left _ (show 0 < (c:ℝ)*(i+1) by positivity)
      calc
        _ = c*r^2*((c-i : ℕ):ℝ)*weight c r i := by
          rw [show (c:ℝ)*(i+1)*(r*weight c r (i+1)) =
                  c*r*((i+1:ℝ)*weight c r (i+1)) by ring, weight_next]
          ring
        _ ≤ (b:ℝ)*((c-i : ℕ):ℝ) * M i := by rw [hrb]; gcongr
        _ ≤ _ := by exact_mod_cast step₀ i
    · left
      apply le_of_mul_le_mul_left _ (show 0 < (b:ℝ)*(i+1) by positivity)
      have hstep : b * (c-i) ≤ c * (b-i) := by
        rw [Nat.mul_sub, Nat.mul_sub, mul_comm b c]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_right i ho) _
      have cmp : (b:ℝ)*((c-i : ℕ):ℝ) ≤ (c:ℝ)*((b-i : ℕ):ℝ) := by exact_mod_cast hstep
      calc
        _ = (b:ℝ)*((c-i : ℕ):ℝ)*(r*weight c r i) := by
          rw [mul_assoc, weight_next]
          ring
        _ ≤ (b:ℝ)*((c-i : ℕ):ℝ) * N i := by gcongr
        _ ≤ (c:ℝ)*((b-i : ℕ):ℝ) * N i := by gcongr
        _ ≤ _ := by exact_mod_cast step₁ i

lemma second_payment (n b c : ℕ) (r : ℝ) (ho : c ≤ b) (hc : 2 ≤ c)
    (hrb : c*r^2 = (b:ℝ)) (second : 1+c^2*(b-1) ≤ n) :
    weight c r 2 + c < (n:ℝ) := by
  have w := weight_next c r 1
  conv at w => rhs; rhs; unfold weight
  rw [Nat.choose_one_right, Nat.cast_sub (by omega : 1 ≤ c)] at w
  norm_num at w
  have eq : 2 * weight c r 2 = (b:ℝ)*c*(c-1) := by
    rw [w, ← hrb]
    ring
  have hn : (1:ℝ) + (c:ℝ)^2 * (b-1) ≤ n := by
    have h : (1:ℝ) + (c:ℝ)^2 * ((b-1:ℕ):ℝ) ≤ n := by exact_mod_cast second
    rwa [Nat.cast_sub (by omega : 1 ≤ b), Nat.cast_one] at h
  have hh : (2:ℝ) ≤ c := by exact_mod_cast hc
  have hbc : (c:ℝ) ≤ b := by exact_mod_cast ho
  have big : (2:ℝ)*c ≤ (b:ℝ)*c*(c-1) := by
    rw [mul_right_comm]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg c)
    nlinarith [mul_nonneg (show 0 ≤ (c:ℝ)-2 by linarith) (show 0 ≤ (b:ℝ) by positivity)]
  nlinarith only [hn,eq,big,mul_le_mul_of_nonneg_right hbc (Nat.cast_nonneg c)]

end NeumannGap
