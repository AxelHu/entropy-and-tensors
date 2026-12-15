import ExteriorEntropy.Dichotomy
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

variable {x y c b L : ℝ}

/-- Competing cost profiles per r normalised sites; r is cast separately
to avoid tying this calculus to a finite-field argument. -/
def curve (k : ℕ) (b L x : ℝ) := min ((1+x)^k-1-L*x) (((k:ℝ)-L)*b*x)

lemma diff_power (k : ℕ) (hy : 0 ≤ y) (hx : y ≤ x) :
    x^(k+1)-y^(k+1) ≤ (k+1:ℝ)*x^k*(x-y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ha := pow_le_pow_left₀ hy hx (k+1)
    push_cast
    rw [pow_succ x (k+1),pow_succ y (k+1),pow_succ x k]
    rw [pow_succ x k] at ih ha
    nlinarith only [mul_le_mul_of_nonneg_left ih (hy.trans hx),
      mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hx)]

lemma above_tangent (k : ℕ) (hx : 0 ≤ x) : k*x ≤ (1+x)^k-1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ]
    nlinarith only [ih,mul_le_mul_of_nonneg_right ih hx,show 0 ≤ (k:ℝ)*x^2 by positivity]

lemma curve_pos (hk : L ≤ k) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    0 ≤ curve k b L x := by
  refine le_min (sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hk hx).trans
    (above_tangent k hx))) ?_
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hk) hb) hx

lemma remainder_scale (k : ℕ) (hx : 0 ≤ x) (hc : 0 ≤ c) (hc' : c ≤ 1) :
    c^(k+1)*((1+x)^(k+1)-1-(k+1:ℝ)*x) ≤
      (1+c*x)^(k+1)-1-(k+1:ℝ)*(c*x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ha : 0 ≤ (1+x)^(k+1)-1-(k+1:ℝ)*x := by
      simpa using sub_nonneg.mpr (above_tangent (k+1) hx)
    have hb := mul_le_mul_of_nonneg_left (show c*(1+x) ≤ 1+c*x by linarith)
      (mul_nonneg (pow_nonneg hc (k+1)) ha)
    have hd := mul_le_mul_of_nonneg_right (show c^(k+2) ≤ c^2 from
      pow_le_pow_of_le_one hc hc' (by omega)) (show 0 ≤ (k+1:ℝ)*x^2 by positivity)
    rw [Nat.cast_succ,pow_succ c (k+1),pow_succ (1+c*x) (k+1),pow_succ (1+x) (k+1)]
    rw [pow_succ c (k+1)] at hd
    nlinarith only [hb,hd,mul_le_mul_of_nonneg_right ih (show 0 ≤ 1+c*x by positivity)]

lemma curve_scale (hk : L ≤ (k+1:ℝ)) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hc : 0 ≤ c) (hc' : c ≤ 1) :
    c^(k+1) * curve (k+1) b L x ≤ curve (k+1) b L (c*x) := by
  have ha : c^(k+1) ≤ c := by
    simpa using (pow_le_pow_of_le_one hc hc' (by omega : 1 ≤ k+1))
  have he := mul_le_mul_of_nonneg_right ha
    (mul_nonneg (sub_nonneg.mpr hk) hx)
  unfold curve
  rw [Nat.cast_succ]
  apply le_min
  · apply (mul_le_mul_of_nonneg_left (min_le_left ..) (pow_nonneg hc _)).trans
    nlinarith only [he,remainder_scale k hx hc hc']
  apply (mul_le_mul_of_nonneg_left (min_le_right ..) (pow_nonneg hc _)).trans
  nlinarith only [mul_le_mul_of_nonneg_right he hb]

end ExteriorEntropy
end
