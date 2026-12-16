import ParabolicLayers.System

/-! Classification of the missing vertical-image, transverse-constant rank-one case. -/

noncomputable section
namespace ParabolicLayers
open Finset Metric MeasureTheory Filter Topology
open scoped Classical

/-- The identity for a normalized affine representative (1, tx+sy+r). -/
def intertwines (a b c u v t s r : ℝ) : Prop :=
  ∀ x y : ℝ, a * (t * (a*x+u) + s * (b*y+c*x+v) + r)
    = c + b * (t*x + s*y + r)

theorem classify {a b c u v t s r : ℝ}
    (ha : a ≠ 1) (hb : b ≠ 0) (hn : t ≠ 0 ∨ s ≠ 0) :
    intertwines a b c u v t s r ↔
      s = 0 ∧ t ≠ 0 ∧ b = a^2 ∧ c = a*t*u + a*(1-a)*r := by
  constructor
  · intro h
    have hs : s = 0 := by
      apply (mul_eq_zero.mp (show (a-1)*b*s = 0 by
        linear_combination h 0 1 - h 0 0)).resolve_left
      exact mul_ne_zero (sub_ne_zero.mpr ha) hb
    subst s
    have ht := hn.resolve_right (not_not_intro rfl)
    have he : b = a^2 := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show (b-a^2)*t = 0 by
        linear_combination h 0 0 - h 1 0)).resolve_right ht
    refine ⟨rfl,ht,he,?_⟩
    subst b
    linear_combination -h 0 0
  · rintro ⟨rfl,-,rfl,rfl⟩ x y
    ring

def primitive (t r x : ℝ) := t*x^2/2+r*x

lemma straighten {a b c u t r : ℝ}
    (hb : b = a^2) (hc : c = a*t*u + a*(1-a)*r) (v x y : ℝ) :
    b*y+c*x+v-primitive t r (a*x+u) =
      a^2*(y-primitive t r x) + (v-primitive t r u) := by
  rw [hb,hc]
  unfold primitive
  ring

lemma our_field (d : Digit) :
    intertwines (1/2) (1/4) (u d) (u d) ((u d)^2+v d) 2 0 0 := by
  intro x y
  ring

end ParabolicLayers
