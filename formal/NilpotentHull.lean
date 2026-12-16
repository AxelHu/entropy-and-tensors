import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Dyadic exponent checks in Sections 4 and 5. Lower-case h,l,t,x,y
represent log H, log L, -log epsilon, log z₁ and log z₂. -/
namespace NilpotentHull

/-- All four candidate counts times the better Jacobian bound;
the worst logarithmic exponent is strictly negative past 3/5. -/
theorem nilpotent_bands (h l t : ℝ) (hh : 0 ≤ h) (ht : 3*h < 5*t) :
    max (max 0 (2*h+2*l-2*t)) (max ((3*h+l)/2) (2*h+l-t)) +
      min (-t-h) (-2*t-2*l) ≤ max (-t-h) ((3*h-5*t)/4) ∧ max (-t-h) ((3*h-5*t)/4) < 0 := by
  constructor
  · have lo := min_le_left (-t-h) (-2*t-2*l)
    have hi := min_le_right (-t-h) (-2*t-2*l)
    have a := le_max_left (-t-h) ((3*h-5*t)/4)
    have b := le_max_right (-t-h) ((3*h-5*t)/4)
    rw [←le_sub_iff_add_le]
    exact max_le (max_le (by linarith) (by linarith)) (max_le (by linarith) (by linarith))
  · exact max_lt (by linarith) (by linarith)

noncomputable def small (h x : ℝ) := max ((h+x)/4) ((h+x)/2)
noncomputable def large (h l x : ℝ) := max (l/2+x) (max (h/4+3*x/4) ((h-l)/4+x/2))

theorem small_pair (h x y : ℝ) (hh : 0 ≤ h) (hx : x ≤ h) (hy : y ≤ h)
    (hz : x+y ≤ 0) : small h x + small h y ≤ h + (x+y)/4 := by
  unfold small
  rw [←le_sub_iff_add_le]
  apply max_le <;> rw [le_sub_iff_add_le,←le_sub_iff_add_le'] <;>
    apply max_le <;> linarith

theorem large_pair (h l x y : ℝ) (hl : 0 ≤ l) (hh : l ≤ h)
    (hx : x ≤ h) (hy : y ≤ h) (hz : x+y ≤ 0) :
    large h l x + large h l y ≤ h + (x+y)/4 := by
  unfold large
  rcases max_choice (l/2+x) (max (h/4+3*x/4) ((h-l)/4+x/2)) with hx' | hx' <;>
    rw [hx']
  · rw [←le_sub_iff_add_le']
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  · rcases max_choice (h/4+3*x/4) ((h-l)/4+x/2) with e | e <;>
      rw [e,←le_sub_iff_add_le'] <;>
      exact max_le (by linarith) (max_le (by linarith) (by linarith))

end NilpotentHull
