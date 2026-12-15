import PlaneDiameter.Turn

/-! Control of the enclosing radius in the variable β. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

def radius (x : ℝ) := 1 / (2*Real.cos x)
def phase (x : ℝ) := x ∈ Set.Icc (0:ℝ) (π/6)

lemma cos_near {x : ℝ} (h : phase x) : 25/29 ≤ Real.cos x := by
  have h' := Real.cos_le_cos_of_nonneg_of_le_pi h.1
    (show π/6 ≤ π by linarith [Real.pi_pos]) h.2
  rw [Real.cos_pi_div_six] at h'
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]

lemma sin_near {x : ℝ} (h : phase x) : |Real.sin x| ≤ 1/2 := by
  rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h.1
    (h.2.trans (by linarith [Real.pi_pos])))]
  rw [← Real.sin_pi_div_six]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [h.1, Real.pi_pos]) (by linarith [Real.pi_pos]) h.2

lemma radius_range {x : ℝ} (h : phase x) : 1/2 ≤ radius x ∧ radius x ≤ 29/50 := by
  have hc := cos_near h
  have hp : 0 < 2 * Real.cos x := by linarith
  unfold radius
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor <;> nlinarith [Real.cos_le_one x]

lemma radius_abs {x : ℝ} (h : phase x) : |radius x| ≤ 29/50 := by
  obtain ⟨h1,h2⟩ := radius_range h
  rw [abs_of_nonneg (by linarith : 0 ≤ radius x)]
  exact h2

lemma radius_sub {x y : ℝ} (hx : phase x) (hy : phase y) :
    radius y - radius x = 2 * radius x * radius y * (Real.cos x - Real.cos y) := by
  have h1 : Real.cos x ≠ 0 := by linarith [cos_near hx]
  have h2 : Real.cos y ≠ 0 := by linarith [cos_near hy]
  unfold radius
  field_simp

lemma cos_near_sub {x y : ℝ} (hx : phase x) (hy : phase y) :
    |Real.cos x - Real.cos y| ≤ 1/2 * |y-x| := by
  have hm : phase ((x+y)/2) := ⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩
  rw [Real.cos_sub_cos,abs_mul,abs_mul]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sin_near hm) (abs_nonneg _)) (abs_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by positivity)).trans
  rw [abs_div,abs_sub_comm x y]
  norm_num
  linarith

lemma radius_circ : radius (π/6) = 1 / Real.sqrt 3 := by
  unfold radius
  rw [Real.cos_pi_div_six]
  ring_nf

lemma radius_up {x : ℝ} (h : phase x) : |radius x| ≤ 1 / Real.sqrt 3 := by
  have h' := Real.cos_le_cos_of_nonneg_of_le_pi h.1
    (show π/6 ≤ π by linarith [Real.pi_pos]) h.2
  rw [Real.cos_pi_div_six] at h'
  rw [abs_of_nonneg (show 0 ≤ radius x by linarith [(radius_range h).1])]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

lemma radius_lip {x y : ℝ} (hx : phase x) (hy : phase y) :
    |radius y - radius x| ≤ 1/3 * |y-x| := by
  rw [radius_sub hx hy,abs_mul,abs_mul,abs_mul]
  calc
    _ ≤ |(2:ℝ)| * (1/Real.sqrt 3) * (1/Real.sqrt 3) * (1/2 * |y-x|) := by
      exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left
        (radius_up hx) (abs_nonneg _)) (radius_up hy) (abs_nonneg _) (by positivity))
        (cos_near_sub hx hy) (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [mul_assoc |(2:ℝ)|,one_div_mul_one_div,Real.mul_self_sqrt (by norm_num)]
      norm_num
      ring
