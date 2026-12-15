import PlaneDiameter.Radius

/-! Tangent bounds for the rotation and real secant factors. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

lemma turn_tan (x y : ℝ) :
    ‖turn y - turn x - (y-x) • (turn x*I)‖ ≤ (y-x)^2/2 := by
  have id : turn y - turn x - (y-x) • (turn x*I) =
      turn x * (turn (y-x) - 1 - ↑(y-x:ℝ)*I) := by
    rw [Complex.real_smul,mul_sub,mul_sub,← turn_add,add_sub_cancel]
    ring
  rw [id,norm_mul,norm_turn,one_mul]
  exact turn_rem (y-x)

lemma turn_re (x : ℝ) : (turn x).re = Real.cos x := by
  simp [turn, exp_mul_I, ← ofReal_cos, ← ofReal_sin]

lemma turn_Tre (x : ℝ) : (turn x * I).re = -Real.sin x := by
  simp [turn, exp_mul_I, ← ofReal_cos, ← ofReal_sin]

lemma cos_tan (x y : ℝ) :
    |Real.cos x-Real.cos y-Real.sin x*(y-x)| ≤ (y-x)^2/2 := by
  have h := (Complex.abs_re_le_norm _).trans (turn_tan x y)
  simp only [sub_re,turn_re,smul_re,turn_Tre,smul_eq_mul] at h
  rw [← abs_neg]
  convert h using 2
  ring

def rate (x : ℝ) := 2 * radius x ^ 2 * Real.sin x

lemma radius_tan {x y : ℝ} (hx : phase x) (hy : phase y) :
    |radius y-radius x-rate x*(y-x)| ≤ 54/100 * (y-x)^2 := by
  have id : radius y-radius x-rate x*(y-x) =
      2*radius x*radius y*(Real.cos x-Real.cos y-Real.sin x*(y-x)) +
      2*radius x*(radius y-radius x)*Real.sin x*(y-x) := by
    unfold rate
    linear_combination radius_sub hx hy
  rw [id]
  apply (abs_add_le _ _).trans
  simp only [abs_mul]
  calc
    _ ≤ |(2:ℝ)| * (29/50) * (29/50) * ((y-x)^2/2) +
        |(2:ℝ)| * (29/50) * (1/3 * |y-x|) * (1/2) * |y-x| := by
      gcongr
      all_goals first | exact radius_abs hx | exact radius_abs hy | exact cos_tan x y |
        exact sin_near hx | exact radius_lip hx hy
    _ ≤ _ := by
      norm_num
      nlinarith [sq_abs (y-x),sq_nonneg (y-x)]
