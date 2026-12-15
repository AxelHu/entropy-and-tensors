import ExteriorEntropy.Finite
import Mathlib.Analysis.SpecialFunctions.Log.Basic

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

variable {x y q m : ℕ}

def lg (q n : ℕ) : ℝ := Real.log n / Real.log q

lemma log_pos (h : 1 < q) : 0 < Real.log q :=
  Real.log_pos (by exact_mod_cast h)

lemma lg_mono (hq : 1 < q) (hx : 0 < x) (h : x ≤ y) : lg q x ≤ lg q y :=
  div_le_div_of_nonneg_right (Real.log_le_log (by positivity) (by exact_mod_cast h))
    (log_pos hq).le

lemma lg_iff (hq : 1 < q) (hx : 0 < x) (hy : 0 < y) :
    lg q x ≤ lg q y ↔ x ≤ y := by
  unfold lg
  rw [div_le_div_iff_of_pos_right (log_pos hq),
    Real.log_le_log_iff (by positivity) (by positivity)]
  exact Nat.cast_le

lemma lg_mul (q : ℕ) (hx : 0 < x) (hy : 0 < y) :
    lg q (x*y) = lg q x + lg q y := by
  simp only [lg,Nat.cast_mul,Real.log_mul (by positivity : (x:ℝ) ≠ 0)
    (by positivity : (y:ℝ) ≠ 0),add_div]

lemma lg_pow (q x n : ℕ) : lg q (x^n) = n*lg q x := by
  rw [lg,Nat.cast_pow,Real.log_pow,lg,mul_div_assoc]

lemma lg_self (h : 1 < q) : lg q q = 1 :=
  div_self (log_pos h).ne'

lemma lg_base (h : 1 < q) (n : ℕ) : lg q (q^n) = n := by
  rw [lg_pow,lg_self h,mul_one]

lemma lg_step (hq : 1 < q) (hr : 0 < r) (hw : r ≤ m) :
    (lg q m-lg q r)*r ≤ 2*((m:ℝ)-r) := by
  have hp : (0:ℝ) < r := by exact_mod_cast hr
  have hm : (r:ℝ) ≤ m := by exact_mod_cast hw
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hl : 1/2 ≤ Real.log q := by
    have hu := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    exact le_trans (by norm_num at hu;linarith : 1/2 ≤ Real.log 2)
      (Real.log_le_log (by norm_num) hq')
  have h1 := Real.log_le_sub_one_of_pos (div_pos (hp.trans_le hm) hp)
  rw [Real.log_div (hp.trans_le hm).ne' hp.ne'] at h1
  unfold lg
  rw [←sub_div,div_mul_eq_mul_div,div_le_iff₀ (log_pos hq)]
  have h2 := mul_le_mul_of_nonneg_right h1 hp.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne',one_mul] at h2
  linarith only [h2,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hm)]

end ExteriorEntropy
end
