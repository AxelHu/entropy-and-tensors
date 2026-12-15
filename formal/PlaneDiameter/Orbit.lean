import PlaneDiameter.TableBound
import PlaneDiameter.Hull
import PlaneDiameter.Turn
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Average chord length around the circle, by integrating a rotating point. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

open intervalIntegral

lemma turn_period : Function.Periodic turn (2*π) := by
  intro t
  rw [turn_add]
  simp [turn,Complex.exp_two_pi_mul_I]

lemma chord_integral :
    (∫ t in (0:ℝ)..(2*π), ‖turn t-1‖) = (8:ℝ) := by
  calc
    _ = ∫ t in (0:ℝ)..(2*π), 2*Real.sin (t/2) := by
      apply integral_congr
      intro t ht
      rw [Set.uIcc_of_le (by positivity)] at ht
      dsimp only
      rw [turn,mul_comm _ I,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_of_nonneg]
      exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith [ht.1]) (by linarith [ht.2]))
    _ = 8 := by
      rw [integral_const_mul,integral_comp_div Real.sin (by norm_num : (2:ℝ) ≠ 0),integral_sin]
      norm_num [show 2*π/2=π by ring]

lemma orbit_base (u : ℝ) :
    (∫ t in (0:ℝ)..(2*π), ‖turn (t+u)-1‖) = (8:ℝ) := by
  let f (t : ℝ) := ‖turn t-1‖
  have hf : Function.Periodic f (2*π) := fun t => by unfold f; rw [turn_period t]
  rw [integral_comp_add_right f u]
  rw [zero_add,add_comm _ u,hf.intervalIntegral_add_eq u 0,zero_add]
  exact chord_integral

lemma chord_eq {x y : ℂ} (h : ‖x‖ = ‖y‖) (t : ℝ) :
    dist x (turn t*y) = ‖x‖ * ‖turn (t+(y.arg-x.arg))-1‖ := by
  have he : x=(‖x‖:ℂ)*turn x.arg := (Complex.norm_mul_exp_arg_mul_I x).symm
  have hy : y=(‖x‖:ℂ)*turn y.arg := by
    rw [h]
    exact (Complex.norm_mul_exp_arg_mul_I y).symm
  have hz : turn t*y-x=x*(turn (t+(y.arg-x.arg))-1) := by
    rw [mul_sub x,mul_one]
    congr 1
    conv_lhs => rw [hy]
    conv_rhs => lhs; rw [he]
    rw [mul_assoc (‖x‖:ℂ),← turn_add]
    rw [show x.arg+(t+(y.arg-x.arg))=t+y.arg by ring,turn_add]
    ring
  rw [dist_comm,dist_eq_norm,hz,norm_mul]

lemma orbit_integral {x y : ℂ} (h : ‖x‖ = ‖y‖) :
    (∫ t in (0:ℝ)..(2*π), dist x (turn t*y)) = ‖x‖*8 := by
  simp only [chord_eq h,integral_const_mul,orbit_base]
