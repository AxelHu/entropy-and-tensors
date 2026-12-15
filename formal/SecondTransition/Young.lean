import SecondTransition.Rows

noncomputable section
namespace SecondTransition
open FactorialThreshold Finset
open scoped Classical

variable {w x e d p u B b β δ : ℝ} {h : ℕ}

variable {z : ℝ}

def output (h : ℕ) (w : ℝ) := ((h+1)-h*w)*w^h-w

def rate (h : ℕ) (z : ℝ) := ((h+1)-h*z)-z/z^h

lemma output_self (h : ℕ) (hz : 0 < z) :
    output h z = rate h z*z^h := by
  unfold output rate
  rw [sub_mul _ (z/z^h),div_mul_cancel₀ _ (by positivity)]

lemma bernoulli_strict (hh : 2 ≤ h) (hz : 0 < z) (hw : 0 < w) (hne : w ≠ z) :
    (h:ℝ)*(z-w)*w^h < w*(z^h-w^h) := by
  induction h,hh using Nat.le_induction with
  | base =>
    push_cast
    linarith only [mul_pos hw (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))]
  | succ n _ ih =>
    have h0 : 0 ≤ (z-w)*(z^n-w^n) := by
      rcases le_total w z with ht|ht
      · exact mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (pow_le_pow_left₀ hw.le ht n))
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht)
        (sub_nonpos.mpr (pow_le_pow_left₀ hz.le ht n))
    rw [Nat.cast_succ,pow_succ,pow_succ z]
    linarith only [mul_lt_mul_of_pos_left ih hw,mul_nonneg hw.le h0]

lemma deficit_identity (hz : 0 < z) (he : (h:ℝ)*z^h = h-1) (w : ℝ) :
    z^h*(rate h z*w^h-output h w) =
    w*(z^h-w^h)-(h:ℝ)*(z-w)*w^h := by
  unfold rate output
  have h0 := mul_div_cancel₀ z (show z^h ≠ 0 by positivity)
  linarith only [congrArg (·*w^h) h0,congrArg (·*((w-z)*w^h)) he]

lemma output_strict (hh : 2 ≤ h) (hz : 0 < z) (he : (h:ℝ)*z^h = h-1)
    (hw : 0 < w) (hne : w ≠ z) :
    output h w < rate h z*w^h := by
  have h0 := sub_pos.mpr (bernoulli_strict hh hz hw hne)
  rw [←deficit_identity hz he] at h0
  exact sub_pos.mp (pos_of_mul_pos_right h0 (pow_nonneg hz.le h))

lemma output_bound (hh : 2 ≤ h) (hz : 0 < z) (he : (h:ℝ)*z^h = h-1)
    (hw : 0 ≤ w) :
    output h w ≤ rate h z*w^h := by
  rcases hw.eq_or_lt with h0 | h0
  · rw [←h0]
    simp [output,zero_pow (show h ≠ 0 by omega)]
  rcases eq_or_ne w z with h1|h1
  · rw [h1,output_self h hz]
  exact (output_strict hh hz he h0 h1).le

lemma rate_range (hh : 2 ≤ h) (hz : 0 < z) (hz' : z < 1) (he : (h:ℝ)*z^h = h-1) :
    0 < rate h z ∧ rate h z ≤ 1 := by
  have h0 := output_strict hh hz he zero_lt_one hz'.ne'
  rw [one_pow,mul_one,output,one_pow] at h0
  have h1 : z^h ≤ z := by
    apply le_trans (pow_le_pow_of_le_one hz.le hz'.le (show 1 ≤ h by omega))
    rw [pow_one]
  have h2 : 1 ≤ z/z^h := (one_le_div₀ (by positivity)).mpr h1
  refine ⟨by linarith only [h0],?_⟩
  unfold rate
  linarith only [h2,he,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) h)]


end SecondTransition
end
