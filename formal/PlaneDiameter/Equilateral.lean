import PlaneDiameter.Rigid

/-! At zero defect the three successive unit arcs run exactly between adjacent vertices. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

def vertex (j : Fin 3) := -spoke (center j) (1 / Real.sqrt 3)

def reuleaux : Set ℂ := {z | ∀ i, dist z (vertex i) ≤ 1}

lemma turn_sum (t : ℝ) : turn t + turn (-t) = ↑(2 * Real.cos t) := by
  have e (x : ℝ) : (turn x).im = Real.sin x := by
    have h := turn_Tre x
    simp only [Complex.mul_I_re,neg_inj] at h
    exact h
  apply Complex.ext
  · rw [add_re,turn_re,turn_re,Real.cos_neg,ofReal_re]; ring
  · rw [add_im,e,e,Real.sin_neg,ofReal_im,add_neg_cancel]

lemma half_ray (a t : ℝ) (ht : |t| = π/6) :
    spoke a (1 / Real.sqrt 3) + spoke (a+2*t) (1 / Real.sqrt 3) = turn (a+t) := by
  have h : 2 * Real.cos t = Real.sqrt 3 := by
    rw [← Real.cos_abs, ht, Real.cos_pi_div_six]; ring
  calc
    _ = ((1 / Real.sqrt 3 : ℝ) : ℂ) * turn (a+t) * (turn t + turn (-t)) := by
      unfold spoke
      rw [mul_add,mul_assoc,←turn_add,mul_assoc,←turn_add]
      ring_nf
    _ = _ := by
      rw [turn_sum,h]
      push_cast
      have hn : (↑(Real.sqrt 3) : ℂ) ≠ 0 := by exact_mod_cast (show Real.sqrt 3 ≠ 0 by positivity)
      field_simp

lemma turn_opp (a : ℝ) : turn (a+π) = -turn a := by
  have h : turn π = -1 := Complex.exp_pi_mul_I
  rw [turn_add,h,mul_neg_one]

lemma plus_vertex (j : Fin 3) :
    vertex (j-1) = spoke (center j+π/3) (1 / Real.sqrt 3) := by
  have hh : turn (center (j-1)+2*π/3) = turn (center j) := by
    simpa only [succeed,angle,mul_zero,add_zero,sub_add_cancel] using
      (succeed_dir (fun _ => 0) 0 (j-1))
  unfold vertex spoke
  rw [turn_add,←hh,←turn_add,
    show center (j-1)+2*π/3+π/3=center (j-1)+π by ring,turn_opp,mul_neg]

lemma minus_vertex (j : Fin 3) :
    vertex (j+1) = spoke (center j+2*(-(π/6))) (1 / Real.sqrt 3) := by
  have hh : turn (center j+2*π/3) = turn (center (j+1)) := by
    simpa only [succeed,angle,mul_zero,add_zero] using
      (succeed_dir (fun _ => 0) 0 j)
  unfold vertex spoke
  rw [←hh,show center j+2*π/3 = center j+2*(-(π/6))+π by ring,turn_opp,mul_neg,neg_neg]

lemma arc_ends (j : Fin 3) :
    vertex (j-1) - vertex j = turn (center j+π/6) ∧
    vertex (j+1) - vertex j = turn (center j+ -(π/6)) := by
  constructor
  · rw [plus_vertex,vertex,sub_neg_eq_add,add_comm,show (π:ℝ)/3=2*(π/6) by ring]
    exact half_ray _ _ (abs_of_pos (by positivity))
  · rw [minus_vertex,vertex,sub_neg_eq_add,add_comm]
    exact half_ray _ _ (by rw [abs_neg,abs_of_pos (by positivity)])
