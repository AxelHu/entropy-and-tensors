import PlaneDiameter.Frame
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Exact quadratic Taylor remainder for a circular arc, using repeated bisection. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

def turn (x : ℝ) := Complex.exp (↑x * I)

lemma norm_turn (x : ℝ) : ‖turn x‖ = 1 := norm_exp_ofReal_mul_I x

lemma turn_add (x y : ℝ) : turn (x+y) = turn x * turn y := by
  simp [turn,add_mul,exp_add]

lemma turn_dist (x : ℝ) : ‖turn x - 1‖ ≤ |x| := by
  simpa only [turn,mul_comm I,Real.norm_eq_abs] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=x))

lemma turn_crude (x : ℝ) : ‖turn x - 1 - ↑x * I‖ ≤ 2*x^2 := by
  by_cases h : |x| ≤ 1
  · have hh := Complex.norm_exp_sub_one_sub_id_le (x:=(x:ℂ)*I) (by simpa using h)
    simp only [Complex.norm_mul,norm_real,Real.norm_eq_abs,norm_I,mul_one,sq_abs] at hh
    exact hh.trans (by nlinarith [sq_nonneg x])
  · apply (norm_sub_le _ _).trans
    simp only [Complex.norm_mul,norm_real,Real.norm_eq_abs,norm_I,mul_one]
    nlinarith [turn_dist x,sq_abs x]

lemma turn_refine (n : ℕ) (x : ℝ) :
    ‖turn x - 1 - ↑x * I‖ ≤ (1/2+2*(1/2:ℝ)^n)*x^2 := by
  induction n generalizing x with
  | zero => norm_num; nlinarith [sq_nonneg x,turn_crude x]
  | succ n ih =>
    have id : turn x - 1 - ↑x * I =
        (turn (x/2) - 1)^2 + 2*(turn (x/2) - 1 - ↑(x/2:ℝ)*I) := by
      rw [show turn x = turn (x/2) * turn (x/2) by rw [← turn_add]; ring_nf]
      push_cast
      ring
    rw [id]
    apply (norm_add_le _ _).trans
    rw [norm_pow,Complex.norm_mul,norm_ofNat]
    have h := pow_le_pow_left₀ (norm_nonneg _) (turn_dist (x/2)) 2
    rw [sq_abs] at h
    rw [pow_succ (1/2:ℝ) n]
    linarith [ih (x/2)]

lemma turn_rem (x : ℝ) : ‖turn x - 1 - ↑x * I‖ ≤ x^2 / 2 := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/2:ℝ))
    (by norm_num) (by norm_num)
  have ht := ((h.const_mul 2).const_add (1/2)).mul_const (x^2)
  simpa [div_eq_mul_inv,mul_comm] using
    (le_of_tendsto_of_tendsto' tendsto_const_nhds ht (fun n => turn_refine n x))
