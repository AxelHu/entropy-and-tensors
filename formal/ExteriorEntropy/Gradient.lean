import ExteriorEntropy.Slope

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

variable {x y c b L : ℝ}

/-- The full lower-degree profile dominates the secant slope, including
when the competing extremisers exchange. -/
theorem gradient (hL : 0 ≤ L) (hL' : L ≤ 1) (hb : 2 ≤ b) (hp : 5^k ≤ b-1)
    (hy : 0 ≤ y) (hx : y ≤ x) :
    curve (k+2) b L x - curve (k+2) b L y ≤
      (k+2-L+(k+2)*curve (k+1) (b-1) 0 x)*(x-y) := by
  have hp' : (0:ℝ) ≤ k := by positivity
  have hx' := hy.trans hx
  have h1 := slope_poly (k+1) b L hy hx
  rw [Nat.cast_succ] at h1
  simp only [curve,Nat.cast_succ,zero_mul,sub_zero] at h1 ⊢
  rw [show (k:ℝ)+1+1 = k+2 by ring] at h1 ⊢
  by_cases hu : (1+x)^(k+1)-1 ≤ (k+1:ℝ)*(b-1)*x
  · rw [min_eq_left hu]
    linarith only [h1]
  rw [min_eq_right (not_le.mp hu).le]
  have h4 : 4 ≤ x := by
    by_contra! h
    have h2 := diff_power k (show (0:ℝ) ≤ 1 by norm_num) (show 1 ≤ 1+x by linarith)
    rw [one_pow,add_sub_cancel_left] at h2
    have h3 := (pow_le_pow_left₀ (by positivity : 0 ≤ 1+x)
      (by linarith : 1+x ≤ 5) k).trans hp
    linarith only [not_le.mp hu,h2,mul_le_mul_of_nonneg_right h3
      (show 0 ≤ (k+1:ℝ)*x by positivity)]
  have h2 := slope_linear (k := k+1) (b := b) (L := L)
    (by push_cast; linarith) (by linarith) hy hx
  simp only [curve,Nat.cast_succ,show (k:ℝ)+1+1 = k+2 by ring] at h2
  apply h2.trans (mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hx))
  have h3 : (k+2-L)*b ≤ (k+1:ℝ)*(b-1)*x := by
    have h5 := mul_le_mul_of_nonneg_left h4
      (show 0 ≤ (k+1:ℝ)*(b-1) by exact mul_nonneg (by positivity) (by linarith))
    nlinarith only [h5,hb,hp',mul_nonneg hL (by linarith : 0 ≤ b),
      mul_nonneg hp' (by linarith : 0 ≤ b-2)]
  linarith only [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (k+2:ℝ)),hp',hL']

end ExteriorEntropy
end
