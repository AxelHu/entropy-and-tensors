import TriangularRates.Group

/-! Equivalence of collinearity in the base, the polynomial change of coordinates, and the parameter test. -/
noncomputable section
namespace TriangularRates
open Finset
open scoped Classical

def layers (a b c u q r : ℝ) : Prop :=
   q*(b-a^2) = 0 ∧ c = a*q*u+(a-b)*r

def primitive (q r x : ℝ) := q*x^2/2+r*x

theorem line_criterion {a b c u q r : ℝ} (ha : a ≠ 0) :
    (∀ x : ℝ, c/a + (b/a)*(q*x+r) = q*(a*x+u)+r) ↔
     layers a b c u q r := by
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    field_simp at h0 h1
    constructor
    · linear_combination h1 - h0
    · linear_combination h0
  · rintro ⟨hc,rfl⟩ x
    field_simp
    linear_combination x*hc

theorem conjugacy (a b c u v q r : ℝ) :
    (∀ x y : ℝ, b*y+c*x+v-primitive q r (a*x+u) =
       b*(y-primitive q r x)+v-primitive q r u) ↔ layers a b c u q r := by
  constructor
  · intro h
    have h1 := h 1 0
    have hm := h (-1) 0
    unfold primitive at h1 hm
    constructor
    · linear_combination h1 + hm
    · linear_combination h1/2 - hm/2
  · rintro ⟨hc,rfl⟩ x y
    unfold primitive
    linear_combination (x^2/2)*hc

lemma two_points {a b c u q r x x' : ℝ} (ha : a ≠ 0) (hx : x ≠ x')
    (h : c/a + (b/a)*(q*x+r) = q*(a*x+u)+r)
    (h' : c/a + (b/a)*(q*x'+r) = q*(a*x'+u)+r) :
    layers a b c u q r := by
  field_simp at h h'
  have hc : q*(b-a^2) = 0 := by
    apply (mul_eq_zero.mp (show (x-x')*(q*(b-a^2)) = 0 by
      linear_combination h - h')).resolve_left (sub_ne_zero.mpr hx)
  exact ⟨hc, by linear_combination h - x*hc⟩

theorem rate_reduction (h hX hZ χ η : ℝ) (hb : h ≤ hX+hZ) :
   min (min h (hX+η)) (min (hZ+χ) (χ+η)) =
   min χ hX + min η (min (h-min χ hX) hZ) := by
  rcases le_total χ hX with hh|hh
  · rw [min_eq_left hh]
    simp only [min_def]
    split_ifs <;> linarith
  · rw [min_eq_right hh]
    simp only [min_def]
    split_ifs <;> linarith

theorem free_reduction (h s sX sπ η : ℝ) (hu : sX ≤ sπ)
    (hh : s ≤ sX+η) (he : s = min h (sπ+η)) :
    s = min h (sX+η) := by
  rcases le_total h (sX+η) with hl|hl
  · rw [min_eq_left hl]
    rw [min_eq_left (by linarith : h ≤ sπ+η)] at he
    exact he
  · rw [min_eq_right hl]
    refine le_antisymm hh ?_
    rw [he]
    exact le_min hl (by linarith)

end TriangularRates
