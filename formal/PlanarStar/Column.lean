import PlanarStar.Modes

/-! A point evaluation bound, followed by testing the column against
the three low modes. We require positivity only on finite samples. -/

open Real Finset
noncomputable section
namespace PlanarStar
set_option maxHeartbeats 850000

def gram (k : ℝ → ℝ → ℝ) {ι : Type*} [Fintype ι] (x a : ι → ℝ) :=
  ∑ i, ∑ j, a i*a j*k (x i) (x j)
def Good (t : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] (x a : ι → ℝ), 0 ≤ gram (residual t) x a

variable {ι : Type} [Fintype ι] {t : ℝ}

lemma col_sq (h : Good t) (ht : 0 ≤ t) (x a : ι → ℝ) (y : ℝ) :
    col x a t y ^2 ≤ 2*gram (residual t) x a := by
  let X := fun i : Option ι => Option.elim i y x
  let b := -col x a t y/2
  let A := fun i : Option ι => Option.elim i b a
  have hq := h _ X A
  have he : gram (residual t) X A =
      b^2*residual t y y + 2*b*col x a t y + gram (residual t) x a := by
    simp only [gram,Fintype.sum_option,X,A,Option.elim_none,Option.elim_some]
    have hf (i) : b*a i*residual t y (x i) = b*(a i*residual t (x i) y) := by
      rw [residual_comm]; ring
    have hg (i) : a i*b*residual t (x i) y = b*(a i*residual t (x i) y) := by ring
    simp only [hf,hg,← mul_sum,sum_add_distrib,col]
    ring
  have hy : residual t y y ≤ 2 := by
    simp only [residual,projK,sub_self,cos_zero,mul_one,chord_self]
    linarith [mul_nonneg ht (show 0 ≤ (2-C)+2*C/3 by linarith [C_bounds.2])]
  rw [he] at hq
  have le := mul_le_mul_of_nonneg_left hy (sq_nonneg b)
  unfold b at hq le
  linarith

lemma test_mode (h : Good t) (ht : 0 ≤ t) (x a : ι → ℝ) (u v w : ℝ)
    (hb : ∀ y, |u+v*cos y+w*sin y| ≤ 1) :
    ((1-t)*((2-C)*u*(∑ i,a i)+(C/3)*
         (v*(∑ i, a i*cos (x i))+w*(∑ i,a i*sin (x i)))))^2 ≤
         2*gram (residual t) x a := by
  have hi (y : ℝ) (_ : y ∈ Set.uIoc 0 (2*π)) :
      ‖col x a t y * (u+v*cos y+w*sin y)‖ ≤ √(2*gram (residual t) x a) := by
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hb y)).trans
      ((le_sqrt_of_sq_le (by rw [sq_abs]; exact col_sq h ht x a y)))
  have hm := intervalIntegral.norm_integral_le_of_norm_le_const hi
  rw [col_modes,Real.norm_eq_abs,sub_zero,mul_assoc,abs_mul,abs_of_pos (by positivity : 0 < 2*π),
      mul_comm _ (2*π)] at hm
  have hu := le_of_mul_le_mul_left hm (by positivity : 0 < 2*π)
  exact (sq_abs _).symm.trans_le ((sq_le_sq₀ (abs_nonneg _) (sqrt_nonneg _)).mpr hu |>.trans
    (sq_sqrt (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (h _ x a))).le)

end PlanarStar
