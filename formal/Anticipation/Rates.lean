import Anticipation.Balls
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

/-! Passing from sublinear digit loss to all exponents on either side of a quarter. -/
open Finset
namespace Anticipation
set_option maxHeartbeats 1200000

open Filter Topology

theorem ratio (a n : ℕ) : scale a / scale (a+n) = 16^n := by
  rw [scale,scale,pow_add]
  field_simp
  rw [← mul_pow];norm_num

theorem rate_identity (s : ℝ) (n : ℕ) :
    ((16:ℝ)^n)^s = (2:ℝ)^((4:ℝ)*s*n) := by
  rw [show (16:ℝ) = (2:ℝ)^(4:ℝ) by norm_num,← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
     ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  congr 1
  ring

theorem sublinear {t : ℝ} (ht : 0 < t) (n : ℕ) :
    (cost n : ℝ) ≤ t*n+(2+1/t) := by
  have h : (n.sqrt:ℝ)^2 ≤ n := by exact_mod_cast Nat.sqrt_le' n
  unfold cost
  push_cast
  have g := mul_le_mul_of_nonneg_left h (sq_nonneg t)
  have u := sq_nonneg (t*(n.sqrt:ℝ)-1)
  apply le_of_mul_le_mul_left _ ht
  field_simp
  nlinarith

theorem rates_above {s : ℝ} (h : 1/4 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (2:ℝ)^(n+cost n) ≤ C * ((16:ℝ)^n)^s := by
  have p : 0 < 4*s-1 := by linarith
  refine ⟨(2:ℝ)^((2:ℝ)+1/(4*s-1)),by positivity,?_⟩
  intro n
  rw [rate_identity,← Real.rpow_add (by norm_num : (0:ℝ) < 2),← Real.rpow_natCast]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  push_cast
  linarith [sublinear p n]

theorem rates_below {s : ℝ} (h : s < 1/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ((16:ℝ)^n)^s ≤ C * (2:ℝ)^(n-cost n) := by
  have p : 0 < 1-4*s := by linarith
  refine ⟨(2:ℝ)^((2:ℝ)+1/(1-4*s)),by positivity,?_⟩
  intro n
  rw [rate_identity,← Real.rpow_natCast,← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have u : (n:ℝ) ≤ ((n-cost n : ℕ):ℝ)+(cost n:ℝ) := by
    exact_mod_cast (by omega : n ≤ n-cost n + cost n)
  linarith [sublinear p n]

theorem approx {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    ∃ m, scale (m+1) ≤ x ∧ x ≤ scale m := by
  classical
  have h : ∃ k, scale k < x := (scale_null.eventually (gt_mem_nhds hx)).exists
  have g := Nat.find_spec h
  cases p : Nat.find h with
  | zero => rw [p,scale_zero] at g; exact (hu.not_gt g).elim
  | succ n =>
    rw [p] at g
    exact ⟨n,g.le,not_lt.mp (Nat.find_min h (m := n) (by omega))⟩

theorem ratio_bounds {R r : ℝ} {a b : ℕ}
    (hr : 0 < r) (hrR : r ≤ R)
    (u : scale (a+1) ≤ R) (v : R ≤ scale a)
    (w : scale (b+1) ≤ r) (z : r ≤ scale b) :
    (16:ℝ)^(b+1-a) ≤ 256*(R/r) ∧ R/r ≤ 256*(16:ℝ)^(b-(a+1)) := by
  constructor
  · by_cases h : a ≤ b+1
    · have he := ratio a (b+1-a)
      rw [Nat.add_sub_of_le h] at he
      rw [← he,scale_succ]
      rw [scale_succ] at u
      rw [← mul_div_assoc]
      rw [div_le_div_iff₀ (by have := scale_pos b; positivity) hr]
      nlinarith [mul_le_mul_of_nonneg_left z (scale_pos a).le,
        mul_le_mul_of_nonneg_right u (scale_pos b).le]
    · rw [Nat.sub_eq_zero_of_le (by omega : b+1 ≤ a),pow_zero]
      linarith [(one_le_div hr).mpr hrR]
  · have h := ratio a (2+(b-(a+1)))
    rw [pow_add,show (16:ℝ)^2 = 256 by norm_num] at h
    rw [← h]
    exact div_le_div₀ (scale_pos _).le v (scale_pos _)
      ((smaller (by omega : b+1 ≤ a+(2+(b-(a+1))))).trans w)

end Anticipation
