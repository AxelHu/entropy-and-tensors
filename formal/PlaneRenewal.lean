import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Two deterministic steps in the escape argument of Section 4. -/
namespace PlaneRenewal
open Finset

/-- After the Zariski-density reduction, testing the two elementary
unipotents already forces the rank-two field to be scalar. -/
theorem scalar (a b c d : ℝ) (hr : a*d-b*c ≠ 0)
    (up : ∀ x y : ℝ, (a*(x+y)+b*y)*(c*x+d*y) =
      (c*(x+y)+d*y)*(a*x+b*y+c*x+d*y))
    (lo : ∀ x y : ℝ, (a*x+b*(x+y))*(a*x+b*y+c*x+d*y) =
      (c*x+d*(x+y))*(a*x+b*y)) :
    b = 0 ∧ c = 0 ∧ a = d ∧ a ≠ 0 := by
  have hc : c = 0 := by nlinarith [up 1 0]
  have hb : b = 0 := by nlinarith [lo 0 1]
  subst c b
  have hd : d ≠ 0 := by intro e; subst d; simp at hr
  have ha : a ≠ 0 := by intro e; subst a; simp at hr
  exact ⟨rfl,rfl,mul_right_cancel₀ hd (by nlinarith [up 0 1]),ha⟩

/-- Once the slopes agree, the full wedge identity rules out
a nonzero translation discrepancy. The test variables are the
coordinates of the invertible affine map A(Bx+d). -/
theorem common_center {a b c d u v p q r : ℝ} (hr : r ≠ 0)
    (hw : ∀ x y : ℝ, (x+(r*u+p-(a*p+b*q)))*y =
                        (y+(r*v+q-(c*p+d*q)))*x) :
    a*(-p/r)+b*(-q/r)+u = -p/r ∧
    c*(-p/r)+d*(-q/r)+v = -q/r := by
  constructor
  · field_simp
    linarith [hw 0 1]
  · field_simp
    linarith [hw 1 0]

/-- The two success counts are read in opposite directions. No
independence of these counts is needed to pass to a common witness. -/
theorem escape {ι : Type*} (good bad : Finset ι) (h : bad.card < good.card)
    (δ b t : ℝ) (hb : 0 ≤ b) (f g : ι → ℝ)
    (hg : ∀ i ∈ good, 3*δ < |f i|)
    (hf : ∀ i ∉ bad, |f i| ≤ |g i| + δ)
    (hp : ∀ i, |g i| * b ≤ t) : 2*δ*b ≤ t := by
  obtain ⟨i,hi,hb'⟩ : ∃ i ∈ good, i ∉ bad := by
    exact not_subset.mp (fun e => h.not_ge (card_le_card e))
  exact (mul_le_mul_of_nonneg_right (show 2*δ ≤ |g i| by
    linarith [hg i hi,hf i hb']) hb).trans (hp i)

end PlaneRenewal
