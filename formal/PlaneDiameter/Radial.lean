import PlaneDiameter.Tangent
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-! Moving point on a changing circle: an explicit remainder. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

lemma smul_norm (r : ℝ) (z : ℂ) : ‖r • z‖ = ‖r‖ * ‖z‖ := by
  rw [Complex.real_smul,norm_mul,norm_real]

def spin (x m : ℝ) := turn x * I * (m:ℂ)

lemma effect (x y m h : ℝ) (hy : y=x+m*h) :
    ‖turn y - turn x - h • spin x m‖ ≤ (m*h)^2/2 := by
  have e : h • spin x m = (y-x) • (turn x*I) := by
    rw [hy,add_sub_cancel_left,Complex.real_smul,Complex.real_smul]
    unfold spin
    push_cast
    ring
  rw [e]
  apply (turn_tan x y).trans_eq
  rw [hy,add_sub_cancel_left]

lemma move (x y m h : ℝ) (hy : y=x+m*h) :
    ‖turn y-turn x‖ ≤ |m| * |h| := by
  rw [hy,turn_add,show turn x*turn (m*h)-turn x=turn x*(turn (m*h)-1) by ring,
    norm_mul,norm_turn,one_mul,← abs_mul]
  exact turn_dist _

def vel (x a m : ℝ) := radius a • spin x m - (rate a/6) • turn x
def radial (x a : ℝ) := radius a • turn x

lemma radial_est {x y a b m h s : ℝ} (ha : phase a) (hb : phase b)
    (hy : y=x+m*h) (hd : b=a-h/6) (hm : |m| ≤ s) :
    ‖radial y b - radial x a - h • vel x a m‖ ≤
      (29/50*s^2/2+s/18+3/200)*h^2 := by
  have id : radial y b - radial x a - h • vel x a m =
      radius a • (turn y - turn x - h • spin x m) +
      (radius b - radius a) • (turn y - turn x) +
      (radius b-radius a - rate a*(b-a)) • turn x := by
    unfold radial vel
    rw [show b-a = -h/6 by linarith]
    module
  have hsub : b - a = -h/6 := by linarith
  rw [id]
  apply (norm_add_le_of_le (norm_add_le_of_le le_rfl le_rfl) le_rfl).trans
  rw [smul_norm,smul_norm,smul_norm,norm_turn,mul_one,
    Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
  calc
    _ ≤ 29/50 * ((m*h)^2/2) + (1/3 * |b-a|) * (|m| * |h|) +
        54/100*(b-a)^2 := by
      exact add_le_add (add_le_add (mul_le_mul (radius_abs ha) (effect _ _ _ _ hy)
        (norm_nonneg _) (by norm_num)) (mul_le_mul (radius_lip ha hb) (move _ _ _ _ hy)
        (norm_nonneg _) (by positivity))) (radius_tan ha hb)
    _ ≤ _ := by
      rw [hsub,abs_div,abs_neg,mul_pow]
      have hp : 0 ≤ s := (abs_nonneg _).trans hm
      have hv := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hm 2) (sq_nonneg h)
      rw [sq_abs] at hv
      have hw := mul_le_mul_of_nonneg_right hm (sq_nonneg |h|)
      rw [sq_abs] at hw
      rw [show 1/3*(|h|/|(6:ℝ)|)*(|m| * |h|) = |m| * h^2/18 by
        norm_num; nlinarith [congrArg (fun z => |m| * z) (sq_abs h)]]
      linarith
