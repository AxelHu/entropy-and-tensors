import PlaneDiameter.Circle

/-! Chord and directional tests before the radius range has been established. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

def spoke (t r : ℝ) : ℂ := (r : ℂ) * turn t

lemma spoke_shift (a t r : ℝ) : turn a * spoke t r = spoke (a+t) r := by
  unfold spoke
  rw [turn_add]
  ring

lemma spoke_norm (a : ℝ) {r : ℝ} (hr : 0≤r) : ‖spoke a r‖ = r := by
  rw [spoke,norm_mul,norm_turn,mul_one,norm_real,Real.norm_of_nonneg hr]

lemma spoke_law (a b r t : ℝ) :
    ‖spoke a r - spoke b t‖^2 = r^2+t^2-2*r*t*Real.cos (a-b) := by
  have e : spoke a r - spoke b t = turn b * (spoke (a-b) r-(t:ℂ)) := by
    rw [mul_sub,spoke_shift,add_sub_cancel]
    simp [spoke,mul_comm]
  rw [e,norm_mul,norm_turn,one_mul,Complex.sq_norm,Complex.normSq_sub,
    ← Complex.sq_norm,← Complex.sq_norm,norm_real,Real.norm_eq_abs,sq_abs]
  simp only [spoke,norm_mul,norm_turn,mul_one,norm_real,Real.norm_eq_abs,sq_abs,
    conj_ofReal,mul_re,ofReal_re,ofReal_im,zero_mul,mul_zero,sub_zero,turn_re]
  ring

lemma spoke_gap {a q b r : ℝ} (hr : 0<r) (hb : b ∈ Set.Icc (0:ℝ) (π/2))
    (hc : 2*r*Real.cos b = 1) (ha : |a-q| ≤ π)
    (h : ‖spoke a r - spoke q r‖ ≤ 1) : |a-q| ≤ π-2*b := by
  by_contra! hh
  have h1 := Real.strictAntiOn_cos (show π-2*b ∈ Set.Icc (0:ℝ) π by
    constructor <;> linarith [hb.1,hb.2]) ⟨abs_nonneg _,ha⟩ hh
  rw [Real.cos_abs,Real.cos_pi_sub,Real.cos_two_mul] at h1
  have hq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [spoke_law] at hq
  linarith [mul_lt_mul_of_pos_left h1 (sq_pos_of_pos hr),congrArg (fun u : ℝ => u^2) hc]

lemma spoke_repr (z : ℂ) (a : ℝ) :
    z = spoke (a+(turn (-a)*z).arg) ‖z‖ := by
  have h := norm_mul_exp_arg_mul_I (turn (-a)*z)
  rw [norm_mul,norm_turn,one_mul] at h
  change spoke _ _ = _ at h
  rw [← spoke_shift,h,← mul_assoc,unrotate,one_mul]

lemma first_angle {z : ℂ} : (turn (-z.arg)*z).arg = 0 := by
  have h : turn (-z.arg)*z = (‖z‖:ℂ) := by
    calc
      _ = turn (-z.arg)*spoke z.arg ‖z‖ := by
        congr 1
        exact (norm_mul_exp_arg_mul_I z).symm
      _ = _ := by rw [spoke_shift]; simp [spoke,turn]
  rw [h,arg_ofReal_of_nonneg (norm_nonneg _)]
