import PolygonStar.Margins
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Arc form in quarter-angle tangent coordinates. Only the argument w
(the difference of angles) enters affinely. -/
noncomputable section
namespace PolygonStar
set_option maxHeartbeats 2000000

def diag₀ (t T w : ℝ) := t-T-(1+T^2)*w
def diag₁ (t T w : ℝ) :=
  t*((1-t^2)/(1+t^2))^2 + 3/2*(T+w) - 5/2*t*(1-t^2)/(1+t^2)^2
def diag₂ (t T w : ℝ) :=
  -4*t/(1+t^2)^2 + 3/2*(T+w) + 5/2*t*(1-t^2)/(1+t^2)^2
def cross (t T : ℝ) :=
  -(t-T)*(16*(1+T^2)*t^2+(16*(1+T^2)*T-9*T^3)*t-9*T^2)/(16*(1+T^2)*(1+t^2))

def form (t T w b X Y : ℝ) :=
  diag₀ t T w*b^2 + 2*cross t T*b*X + diag₁ t T w*X^2 + diag₂ t T w*Y^2

lemma form_nonneg (t T w b X Y : ℝ)
    (h : 0 < diag₀ t T w) (hj : 0 < diag₂ t T w)
    (hd : 0 < diag₀ t T w * diag₁ t T w - (cross t T)^2) :
    0 ≤ form t T w b X Y := by
  refine nonneg_of_mul_nonneg_right ?_ h
  unfold form
  nlinarith only [sq_nonneg (diag₀ t T w*b+cross t T*X),
    mul_nonneg hd.le (sq_nonneg X),mul_nonneg (mul_pos h hj).le (sq_nonneg Y)]

namespace Margins
def cutF (a b r W V : ℝ) := (a-b)*r*V-(b^2+r^2)*W
def cutG (a b r W V : ℝ) := 2*a*(r^2-a^2)^2*V +
  3*(b*V+r*W)*(a^2+r^2)^2-5*a*r^2*(r^2-a^2)*V
def cutJ (a b r W V : ℝ) := 3*(b*V+r*W)*(a^2+r^2)^2+
  5*a*r^2*(r^2-a^2)*V-8*a*r^4*V
def cutR (a b r : ℝ) := (a-b)*(16*(b^2+r^2)*a^2+
  (16*(b^2+r^2)*b-9*b^3)*a-9*b^2*r^2)

lemma recover (a b r W V : ℝ) (hr : 0 < r) (hv : 0 < V)
    (hf : 0 < cutF a b r W V) (hj : 0 < cutJ a b r W V)
    (hd : 0 < cutF a b r W V*cutG a b r W V*256*(b^2+r^2)^2-
      2*r*(cutR a b r)^2*V^2) (z X Y : ℝ) :
    0 ≤ form (a/r) (b/r) (W/V) z X Y := by
  have h₁ := show 0 < r^2 + a^2 by positivity
  have h₂ := show 0 < r^2 + b^2 by positivity
  have ef : diag₀ (a/r) (b/r) (W/V) = cutF a b r W V / (r^2*V) := by
    unfold cutF diag₀; field_simp; ring
  have eg : diag₁ (a/r) (b/r) (W/V) = cutG a b r W V / (2*r*(a^2+r^2)^2*V) := by
    unfold cutG diag₁; field_simp; ring
  have ej : diag₂ (a/r) (b/r) (W/V) = cutJ a b r W V / (2*r*(a^2+r^2)^2*V) := by
    unfold cutJ diag₂; field_simp; ring
  have ec : cross (a/r) (b/r) = -cutR a b r / (16*r*(a^2+r^2)*(b^2+r^2)) := by
    unfold cutR cross; field_simp; ring
  refine form_nonneg _ _ _ _ _ _ (by rw [ef]; positivity) (by rw [ej]; positivity) ?_
  rw [ef,eg,ec]
  field_simp
  linarith only [hd]
end Margins
end PolygonStar
