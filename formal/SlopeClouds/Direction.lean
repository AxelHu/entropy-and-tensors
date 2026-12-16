import SlopeClouds.Lipschitz
import SlopeClouds.CantorPack
import SlopeClouds.Line

noncomputable section
namespace SlopeClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

/-- Signed Euclidean coordinate of the orthogonal projection onto (1,v). -/
def denom (v : ℝ) := Real.sqrt (1+v^2)
def direction (v : ℝ) (x : Plane) := (x 0 + v * x 1)/denom v
def imageAt (v : ℝ) := direction v '' K

lemma denom_pos (v : ℝ) : 0 < denom v := by unfold denom; positivity
lemma denom_low (v : ℝ) : 1 ≤ denom v := by
  rw [denom,Real.le_sqrt (by norm_num) (by positivity)]
  nlinarith
lemma denom_hi {v : ℝ} (hv : 0 ≤ v) : denom v ≤ 1+v := by
  rw [denom,Real.sqrt_le_iff]
  constructor <;> nlinarith
lemma denom_mid {v : ℝ} (hv : 0 ≤ v) : v ≤ denom v := by
  rw [denom,Real.le_sqrt hv (by positivity)]
  linarith

lemma direction_dist {v : ℝ} (x y : Plane) :
    dist (direction v x) (direction v y) =
     |(x 0-y 0)+v*(x 1-y 1)|/denom v := by
  rw [Real.dist_eq,direction,direction,← sub_div,abs_div,abs_of_pos (denom_pos _)]
  congr 2
  ring

lemma direction_far {v : ℝ} (hv : 4 ≤ v) {x y : Plane} (hx : x ∈ K) (hy : y ∈ K) :
    |x 1-y 1| ≤ 3*dist (direction v x) (direction v y) ∧
    dist (direction v x) (direction v y) ≤ 2*|x 1-y 1| := by
  rw [direction_dist]
  have hv₀ : 0 ≤ v := by linarith
  have a := abs_add_le (x 0-y 0) (v*(x 1-y 1))
  have b := abs_sub ((x 0-y 0)+v*(x 1-y 1)) (x 0-y 0)
  rw [add_sub_cancel_left] at b
  rw [abs_mul,abs_of_nonneg hv₀] at a b
  have c := K_lip hx hy
  have he := abs_nonneg (x 1-y 1)
  constructor
  · rw [← mul_div_assoc,le_div_iff₀ (denom_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right (denom_hi hv₀) he,
      mul_le_mul_of_nonneg_right hv he]
  · rw [div_le_iff₀ (denom_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right (denom_mid hv₀) he,
      mul_le_mul_of_nonneg_right hv he]

lemma upper_far {v R r : ℝ} (hv : 4 ≤ v) {z : ℝ} (hz : z ∈ imageAt v)
    (hr : 0 < r) (h : r ≤ R) (hR : R < 1/3) :
    (N (imageAt v ∩ closedBall z R) r:ℝ) ≤ 16*(R/r)^(1/2:ℝ) := by
  obtain ⟨w,hw,rfl⟩ := hz
  obtain ⟨f,hf,hsep⟩ := separated_points (K:=imageAt v ∩ closedBall (direction v w) R)
    (r:=r) (le_refl _)
  choose g hg eg using fun i => (show ∃ x ∈ K, direction v x = f i from (hf i).1)
  have hd (i) : |g i 1-w 1| ≤ 3*R := by
    refine (direction_far hv (hg i) hw).1.trans ?_
    rw [eg]
    exact mul_le_mul_of_nonneg_left (mem_closedBall.mp (hf i).2) (by norm_num)
  have he (i j) (hne : i ≠ j) : r < 2*|g i 1-g j 1| := by
    simpa only [eg] using (show r < dist (direction v (g i)) (direction v (g j)) by
      rw [eg,eg]; exact hsep i j hne).trans_le (direction_far hv (hg i) (hg j)).2
  have hp := cantor_packing hr (show r ≤ 3*R by linarith) (by linarith)
    (K_C hw) _ (fun i => K_C (hg i)) hd he
  rw [Fintype.card_fin] at hp
  have hR₀ := hr.trans_le h
  refine hp.trans ?_
  rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow,← sq_le_sq₀ (by positivity)
    (by positivity),mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  rw [mul_div_assoc]
  have hu : 0 ≤ R/r := by have := hr.trans_le h; positivity
  linarith

end SlopeClouds
