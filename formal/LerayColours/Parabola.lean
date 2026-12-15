import LerayColours.Arrows
import Mathlib.Tactic.Linarith

/-! The exact quadratic maximum in the Erdős–Gallai number. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

def limit (d : ℕ) := (d+3)^2 / 4 - 1

lemma bound_quad (d r : ℕ) : r*(d+3) ≤ r*r + (d+3)^2 / 4 := by
  have h : 4*(r*(d+3)) ≤ 4*(r*r) + (d+3)^2 := by
    nlinarith [sq_nonneg ((2*r:ℤ) - (d+3:ℤ))]
  omega

lemma limit_le (d : ℕ) : d ≤ limit d := by
  unfold limit
  have h := bound_quad d 1
  rw [one_mul,one_mul] at h
  omega

lemma threshold {d r n m : ℕ} (h : limit d < n) (hm : m+r=n+1) :
    r*(d+2) < m + r*r := by
  have e := bound_quad d r
  rw [show r*(d+3) = r*(d+2)+r by ring] at e
  unfold limit at h
  omega

end LerayColours
