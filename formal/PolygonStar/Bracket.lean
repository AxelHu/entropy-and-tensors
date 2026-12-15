import PolygonStar.Chart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Two rational approximations, proved on the entire real line.
The signs reverse automatically on the negative half-line. -/
noncomputable section
namespace PolygonStar
open Real
set_option maxHeartbeats 1800000

private lemma dlow (x : ℝ) : HasDerivAt (fun t => arctan t - approx false t)
    (72*x^6*(5*x^2+3)/((1+x^2)*(9*x^4+36*x^2+15)^2)) x := by
  have h := hasDerivAt_id' x
  have h2 := h.pow 2
  have h4 := h.pow 4
  have hp := h.mul ((h2.const_mul 31).add_const 15)
  have hq := ((h4.const_mul 9).add (h2.const_mul 36)).add_const 15
  have hn : 9*x^4+36*x^2+15 ≠ 0 := by positivity
  convert (hasDerivAt_arctan x).sub (hp.div hq hn) using 1
  norm_num
  field_simp
  ring

private lemma dhigh (x : ℝ) : HasDerivAt (fun t => approx true t - arctan t)
    (6400*x^12*(37*x^2+12)/((1+x^2)*(925*x^6+4725*x^4+5355*x^2+1155)^2)) x := by
  have h := hasDerivAt_id' x
  have h2 := h.pow 2
  have h4 := h.pow 4
  have h6 := h.pow 6
  have hp := h.mul ((((h6.const_mul 256).add (h4.const_mul 3171)).add
    (h2.const_mul 4970)).add_const 1155)
  have hq := (((h6.const_mul 925).add (h4.const_mul 4725)).add
    (h2.const_mul 5355)).add_const 1155
  have hn : 925*x^6+4725*x^4+5355*x^2+1155 ≠ 0 := by positivity
  convert (hp.div hq hn).sub (hasDerivAt_arctan x) using 1
  norm_num
  field_simp
  ring

theorem bracket (x : ℝ) :
    (approx false x ≤ arctan x ∧ arctan x ≤ approx true x) ∨
    (approx true x ≤ arctan x ∧ arctan x ≤ approx false x) := by
  have hl : Monotone (fun t => arctan t - approx false t) :=
    monotone_of_deriv_nonneg (fun y => (dlow y).differentiableAt)
      (fun y => by rw [(dlow y).deriv]; positivity)
  have hu : Monotone (fun t => approx true t - arctan t) :=
    monotone_of_deriv_nonneg (fun y => (dhigh y).differentiableAt)
      (fun y => by rw [(dhigh y).deriv]; positivity)
  rcases le_total 0 x with h|h
  · have hl' := hl h
    have hu' := hu h
    norm_num [show approx true 0 = 0 by norm_num [approx],
      show approx false 0 = 0 by norm_num [approx]] at hl' hu'
    exact Or.inl ⟨hl',hu'⟩
  · have hl' := hl h
    have hu' := hu h
    norm_num [show approx true 0 = 0 by norm_num [approx],
      show approx false 0 = 0 by norm_num [approx]] at hl' hu'
    exact Or.inr ⟨hu',hl'⟩
end PolygonStar
