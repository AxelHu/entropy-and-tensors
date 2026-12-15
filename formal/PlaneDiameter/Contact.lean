import PlaneDiameter.Interpolate
import PlaneDiameter.Disk

/-! The exposed unit-circle portions of the three-dent enlargement. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

def angle (k : Param) (θ : ℝ) (j : Fin 3) := center j+slope k j*θ
def opposite (k : Param) (θ : ℝ) (j : Fin 3) := -radial (angle k θ j) (beta θ)
def body (k : Param) (θ : ℝ) :=
  {z | ‖z‖ ≤ radius (beta θ) ∧ ∀ j, dist z (opposite k θ j) ≤ 1}

lemma unrotate (x : ℝ) : turn x * turn (-x) = 1 := by
  rw [← turn_add]
  simp [turn]

lemma radius_id {b : ℝ} (hb : phase b) : 2 * radius b * Real.cos b = 1 := by
  have hc : Real.cos b ≠ 0 := by linarith [cos_near hb]
  unfold radius
  field_simp

lemma cap_angle {b : ℝ} {u : ℂ} (hb : phase b)
    (hu : ‖u‖ = 1) (hr : ‖u-(radius b:ℂ)‖ ≤ radius b) :
    |u.arg| ≤ b := by
  have h := pow_le_pow_left₀ (norm_nonneg _) hr 2
  rw [Complex.sq_norm,Complex.normSq_sub,← Complex.sq_norm,← Complex.sq_norm,hu,norm_real,Real.norm_eq_abs,sq_abs] at h
  simp only [conj_ofReal,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero] at h
  have hh : Real.cos b ≤ u.re := by
    have hp : 0 < radius b := by linarith [(radius_range hb).1]
    exact le_of_mul_le_mul_left (by linarith [radius_id hb] :
      2*radius b*Real.cos b ≤ 2*radius b*u.re) (by positivity)
  have hz : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  by_contra! hgt
  have hm := Real.strictAntiOn_cos (show b ∈ Set.Icc (0:ℝ) π from
    ⟨hb.1,by linarith [hb.2,Real.pi_pos]⟩) ⟨abs_nonneg _,abs_arg_le_pi u⟩ hgt
  rw [Real.cos_abs,cos_arg hz,hu,div_one] at hm
  linarith

lemma inner_arc {k : Param} {θ : ℝ} {z : ℂ} (hb : phase (beta θ))
    (hp : 0 < beta θ) (hz : ‖z‖ ≤ radius (beta θ))
    {j : Fin 3} (hd : dist z (opposite k θ j) = 1) : z ∈ trace k θ := by
  let a := angle k θ j
  let r := radius (beta θ)
  let u := turn (-a)*z + (r:ℂ)
  have hv : turn a * u = z-opposite k θ j := by
    unfold u opposite radial
    rw [Complex.real_smul,mul_add,← mul_assoc,unrotate,one_mul,sub_neg_eq_add]
    unfold a r
    ring
  have hu : ‖u‖=1 := by
    rw [dist_eq_norm,← hv,norm_mul,norm_turn,one_mul] at hd
    exact hd
  have hr : |u.arg| ≤ beta θ := by
    apply cap_angle hb hu
    unfold u r
    rw [add_sub_cancel_right,norm_mul,norm_turn,one_mul]
    exact hz
  refine ⟨j,u.arg/beta θ,Or.inl ⟨?_,?_⟩⟩
  · rw [abs_div,abs_of_pos hp]
    exact (div_le_one hp).mpr hr
  · have he : turn u.arg = u := by
      simpa only [hu,ofReal_one,one_mul] using norm_mul_exp_arg_mul_I u
    have hi : center j + u.arg / beta θ * π / 6 + innerSlope k j (u.arg / beta θ) * θ =
        a+u.arg := by
      have h1 := div_mul_cancel₀ u.arg hp.ne'
      unfold a angle innerSlope
      unfold beta at *
      linarith
    rw [xArc,hi,turn_add,he,hv,opposite,angle,sub_neg_eq_add,add_sub_cancel_right]
