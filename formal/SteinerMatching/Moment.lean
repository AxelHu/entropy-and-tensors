import SteinerMatching.Covariance
import SteinerMatching.Table

/-! Moment calculations at a weighted center. -/
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace SteinerMatching
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 1400000

variable [Fintype ι]

lemma centered_left {x : ι → E} {w : ι → ℝ} (hw : ∑ i, w i • x i = 0)
    (f : ι → ℝ) :
    (∑ i, ∑ j, f i*(w j*⟪x i,x j⟫)) = 0 := by
  apply sum_eq_zero
  intro i _
  rw [← mul_sum]
  suffices ∑ j, w j*⟪x i,x j⟫ = 0 by rw [this,mul_zero]
  simp only [← real_inner_smul_right,← inner_sum,hw,inner_zero_right]

lemma centered_right {x : ι → E} {w : ι → ℝ} (hw : ∑ i, w i • x i = 0)
    (f : ι → ℝ) :
    (∑ i, ∑ j, f j*(w i*⟪x i,x j⟫)) = 0 := by
  rw [sum_comm]
  refine Eq.trans ?_ (centered_left hw f)
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [real_inner_comm (x i) (x j)]

lemma centered_first {x : ι → E} {w : ι → ℝ} (hw : ∑ i, w i • x i = 0) :
    total (fun i j => w i*w j*dist (x i) (x j)^2) = quad w x*(∑ i, w i) := by
  have h (i j : ι) : w i*w j*dist (x i) (x j)^2 =
      w i*‖x i‖^2*w j+w i*(w j*‖x j‖^2)-2*(w i*(w j*⟪x i,x j⟫)) := by
    rw [dist_eq_norm,norm_sub_sq_real]
    ring
  unfold total quad
  simp only [h,sum_sub_distrib,sum_add_distrib]
  rw [← sum_mul_sum, ← sum_mul_sum,
      show ∑ i, ∑ j, 2*(w i*(w j*⟪x i,x j⟫)) = 0 by
        have hn := congrArg (fun a : ℝ => 2*a) (centered_left hw w)
        simpa only [mul_sum,mul_zero] using hn]
  ring

omit [InnerProductSpace ℝ E] in
lemma centered_cost {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hR : ∑ i, r i = 1)
    (x : ι → E) :
    (∑ i, ‖x i‖)^2 ≤ quad (fun i => (r i)⁻¹) x := by
  have h := cauchy univ r (fun i => (r i)⁻¹*‖x i‖^2) (fun i => ‖x i‖)
    (fun i _ => (hr i).le) (fun i _ => mul_nonneg (inv_pos.mpr (hr _)).le (sq_nonneg _))
    (fun i _ => by rw [← mul_assoc,mul_inv_cancel₀ (hr _).ne',one_mul])
  rwa [hR,one_mul] at h

def gap (r : ℝ) (x : E) := r⁻¹*‖x‖^2-r

lemma single_bound (x y : E) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    r⁻¹*s⁻¹*(low r s (dist x y)*high r s (dist x y)) ≤
      4*(r*s-gap r x*gap s y + gap r x*(s⁻¹*⟪x,y⟫) + gap s y*(r⁻¹*⟪x,y⟫)
        - r⁻¹*s⁻¹*⟪x,y⟫^2) := by
  unfold low high gap
  rw [dist_eq_norm, norm_sub_sq_real]
  field_simp
  linarith only [sq_nonneg ((‖x‖^2-r^2)-(‖y‖^2-s^2))]

lemma centered_second {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hR : ∑ i, r i = 1)
    {x : ι → E} (hw : ∑ i, (r i)⁻¹ • x i = 0) :
    total (fun i j => (r i)⁻¹*(r j)⁻¹*
      (low (r i) (r j) (dist (x i) (x j))*high (r i) (r j) (dist (x i) (x j)))) ≤
      2*(1-(quad (fun i => (r i)⁻¹) x-1)^2-energy (fun i => (r i)⁻¹) x) := by
  let w := fun i => (r i)⁻¹
  let b := fun i => gap (r i) (x i)
  have he : ∑ i, b i = quad w x-1 := by simp [b,gap,sum_sub_distrib,hR,quad,w]
  apply le_trans (total_mono fun i j => single_bound (x i) (x j) (hr i) (hr j))
  rw [total_mul]
  simp only [total,sum_sub_distrib,sum_add_distrib]
  have h₁ := centered_left hw b
  have h₂ := centered_right hw b
  rw [h₁,h₂,← sum_mul_sum,← sum_mul_sum,hR,he]
  unfold energy w
  exact le_of_eq (by ring)

end SteinerMatching
