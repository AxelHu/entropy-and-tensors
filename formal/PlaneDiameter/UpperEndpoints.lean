import PlaneDiameter.Tables
import Mathlib.Tactic.FieldSimp

/-! The exact identifications at the six joins of the upper grid.
They justify using left endpoints only, also when one of the outer
arcs has collapsed. -/

namespace PlaneDiameter.UpperEndpoints

open scoped Real

private theorem turn_cancel (x : ℝ) : turn (-x)*turn x = 1 := by
  rw [← turn_add,neg_add_cancel]
  simp [turn]

private theorem turn_cos (x : ℝ) :
    turn x + turn (-x) = ((2*Real.cos x : ℝ) : ℂ) := by
  unfold turn
  rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.sin_neg, Real.cos_neg]
  push_cast
  ring

theorem unit_join (x : ℝ) (h : Real.cos x ≠ 0) :
    turn x - (radius x:ℂ) = (radius x:ℂ)*turn (2*x) := by
  let c : ℂ := ((2*Real.cos x : ℝ) : ℂ)
  have hR : (2:ℝ)*Real.cos x ≠ 0 := mul_ne_zero (by norm_num) h
  have hc : c ≠ 0 := by
    unfold c
    exact_mod_cast hR
  have hcr : c * (radius x : ℂ) = 1 := by
    have he : (2*Real.cos x)*(1/(2*Real.cos x)) = 1 := by field_simp
    unfold c radius
    exact_mod_cast he
  have hw : turn x*turn x = turn (2*x) := by rw [← turn_add,two_mul]
  apply mul_left_cancel₀ hc
  calc
    _ = c*turn x - 1 := by rw [mul_sub,hcr]
    _ = turn x*turn x + turn (-x)*turn x - 1 := by unfold c; rw [← turn_cos,add_mul]
    _ = _ := by rw [turn_cancel,hw,add_sub_cancel_right,← mul_assoc,hcr,one_mul]

theorem inner_to_outer_end (a b : ℝ) (hb : Real.cos b ≠ 0) :
    turn (a+b) - (radius b:ℂ)*turn a = (radius b:ℂ)*turn (a+2*b) := by
  rw [turn_add a b, turn_add a (2*b)]
  calc
    _ = turn a*(turn b-(radius b:ℂ)) := by ring
    _ = _ := by rw [unit_join b hb]; ring

theorem inner_from_outer_start (a b : ℝ) (hb : Real.cos b ≠ 0) :
    turn (a-b) - (radius b:ℂ)*turn a = (radius b:ℂ)*turn (a-2*b) := by
  have hu := inner_to_outer_end a (-b) (by simpa using hb)
  simpa only [radius, Real.cos_neg, sub_eq_add_neg, mul_neg] using hu

theorem center_succ (j : Fin 3) :
    center j+2*Real.pi/3 =
      center (j+1) + if j = 2 then 2*Real.pi else 0 := by
  fin_cases j
  · change center 0+2*Real.pi/3 = center 1 + if (0:Fin 3)=2 then 2*Real.pi else 0
    rw [if_neg (by decide)]
    norm_num [center]
  · change center 1+2*Real.pi/3 = center 2 + if (1:Fin 3)=2 then 2*Real.pi else 0
    rw [if_neg (by decide)]
    norm_num [center]
    ring
  · change center 2+2*Real.pi/3 = center 0 + if (2:Fin 3)=2 then 2*Real.pi else 0
    rw [if_pos rfl]
    norm_num [center]
    ring

theorem turn_period (a : ℝ) : turn (a+2*Real.pi) = turn a := by
  rw [turn_add]
  have h : turn (2*Real.pi) = 1 := by
    simp only [turn, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]
  rw [h,mul_one]

theorem outer_to_next_inner (k : Param) (hk : Triangle k) (θ : ℝ) (j : Fin 3) :
    turn (angle k θ j+2*beta θ+θ*(1-k j)) =
      turn (angle k θ (j+1)-2*beta θ) := by
  have he : angle k θ j+2*beta θ+θ*(1-k j) =
      (angle k θ (j+1)-2*beta θ) + if j=2 then 2*Real.pi else 0 := by
    unfold angle beta
    linear_combination center_succ j - θ * outer_span hk j
  rw [he]
  by_cases hj : j=2
  · rw [if_pos hj,turn_period]
  · rw [if_neg hj,add_zero]

end PlaneDiameter.UpperEndpoints
