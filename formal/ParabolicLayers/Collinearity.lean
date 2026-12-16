import ParabolicLayers.Field

/-! Determinant tests for a projectively covariant affine vector field. -/

noncomputable section
namespace ParabolicLayers
open Finset Metric MeasureTheory Filter Topology
open scoped Classical

def parallel (a b c u v p q w t s r : ℝ) : Prop :=
  ∀ x y : ℝ, (p*(a*x+u)+q*(b*y+c*x+v)+w)*(c*(p*x+q*y+w)+b*(t*x+s*y+r))
    = a*(p*x+q*y+w)*(t*(a*x+u)+s*(b*y+c*x+v)+r)

variable {a b c u v p q w t s r : ℝ}

lemma y_test (h : parallel a b c u v p q w t s r)
    (hb : b ≠ 0) (hq : q ≠ 0) : c*q + (b-a)*s = 0 := by
  apply (mul_eq_zero.mp (show b*q*(c*q + (b-a)*s) = 0 by
    linear_combination (h 0 1 + h 0 (-1))/2 - h 0 0)).resolve_left
  exact mul_ne_zero hb hq

lemma x_test (h : parallel a b c u v p 0 w t s r)
    (ha : a ≠ 0) (hp : p ≠ 0) : c*(p-s) + (b-a)*t = 0 := by
  apply (mul_eq_zero.mp (show a*p*(c*(p-s) + (b-a)*t) = 0 by
    linear_combination (h 1 0 + h (-1) 0)/2 - h 0 0)).resolve_left
  exact mul_ne_zero ha hp

lemma fixed_test (h : parallel a b c u v p 0 w t p r)
    (ha : a ≠ 0) (hb : b ≠ 0) (hp : p ≠ 0)
    {x y : ℝ} (hx : p*x+w = 0) (hy : t*x+p*y+r = 0) :
    a*x+u=x ∧ b*y+c*x+v=y := by
  have hz := h x (y+1)
  have he : p*(a*x+u)+w = 0 := by
    have he₁ : p*x+0*(y+1)+w = 0 := by linarith
    have he₂ : t*x+p*(y+1)+r = p := by linarith
    rw [he₁,he₂] at hz
    simp only [zero_mul,add_zero,mul_zero,zero_add] at hz
    exact (mul_eq_zero.mp hz).resolve_right (mul_ne_zero hb hp)
  have ex : a*x+u=x := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show p*(a*x+u-x) = 0 by linarith)).resolve_left hp
  have hs := h (x+1) y
  have hl := h (x-1) y
  have hh : p*(a*(x+1)+u)+0*(b*y+c*(x+1)+v)+w = p*a := by linarith
  have hk : p*(a*(x-1)+u)+0*(b*y+c*(x-1)+v)+w = -(p*a) := by linarith
  rw [hh,show p*(x+1)+0*y+w = p by linarith] at hs
  rw [hk,show p*(x-1)+0*y+w = -p by linarith] at hl
  have eg : (p*a)*(p*(b*y+c*x+v-y)) = 0 := by
    linear_combination (hl - hs)/2 + (p*a)*t*ex.symm + p*a*(b-1)*hy
  exact ⟨ex,sub_eq_zero.mp ((mul_eq_zero.mp
    ((mul_eq_zero.mp eg).resolve_left (mul_ne_zero hp ha))).resolve_left hp)⟩

lemma normalized (h : parallel a b c u v 0 0 w t s r) (hw : w ≠ 0) :
    intertwines a b c u v (t/w) (s/w) (r/w) := by
  intro x y
  have he := h x y
  simp only [zero_mul,zero_add] at he
  rw [mul_assoc a w _,mul_left_comm a w _] at he
  have ht := mul_left_cancel₀ hw he
  field_simp
  linear_combination -ht

end ParabolicLayers
