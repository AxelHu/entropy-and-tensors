import TriangularRates.Group

/-! Absolute cross-term control for any finite list of simultaneous perturbations. -/
noncomputable section
namespace TriangularRates
open Finset
open scoped Classical

namespace G

def total (l : List (G × ℝ)) : G := (l.map Prod.fst).prod

def budget (f : G × ℝ → ℝ) (l : List (G × ℝ)) :=
  (l.map fun p => |f p|).sum

lemma budget_nn (f : G × ℝ → ℝ) (l : List (G × ℝ)) : 0 ≤ budget f l := by
  induction l with
  | nil => simp [budget]
  | cons p l ih =>
    change 0 ≤ |f p| + budget f l
    exact add_nonneg (abs_nonneg _) ih

def xs := budget fun p => p.1.x
def ts := budget fun p => p.1.t
def err := budget fun p => p.1.y-p.2
def scalars (l : List (G × ℝ)) := (l.map Prod.snd).sum

theorem cross_error (l : List (G × ℝ)) :
    |(total l).x| ≤ xs l ∧ |(total l).t| ≤ ts l ∧
    |(total l).y-scalars l| ≤ err l + ts l*xs l := by
  induction l with
  | nil => simp [total,xs,ts,err,budget,scalars]
  | cons p l ih =>
    change |p.1.x + (total l).x| ≤ |p.1.x| + xs l ∧
     |p.1.t + (total l).t| ≤ |p.1.t| + ts l ∧
     |p.1.y + (total l).y +p.1.t*(total l).x-(p.2+scalars l)| ≤
       |p.1.y-p.2|+err l+(|p.1.t|+ts l)*(|p.1.x|+xs l)
    refine ⟨(abs_add_le _ _).trans (add_le_add le_rfl ih.1),
            (abs_add_le _ _).trans (add_le_add le_rfl ih.2.1),?_⟩
    rw [show p.1.y + (total l).y +p.1.t*(total l).x-(p.2+scalars l) =
       (p.1.y-p.2)+((total l).y-scalars l)+p.1.t*(total l).x by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    refine (add_le_add (abs_add_le _ _) (mul_le_mul_of_nonneg_left ih.1
      (abs_nonneg p.1.t))).trans ?_
    have ht : 0 ≤ ts l := budget_nn _ _
    linarith [ih.2.2, mul_nonneg (abs_nonneg p.1.x) ht,
      mul_nonneg (abs_nonneg p.1.t) (abs_nonneg p.1.x)]

theorem cross_small {l : List (G × ℝ)} {ρ : ℝ}
    (hx : xs l ≤ ρ) (ht : ts l ≤ ρ) (he : err l ≤ ρ^2) :
    |(total l).x| ≤ ρ ∧ |(total l).t| ≤ ρ ∧
      |(total l).y-scalars l| ≤ 2*ρ^2 := by
  obtain ⟨ax,at',ae⟩ := cross_error l
  refine ⟨ax.trans hx,at'.trans ht,ae.trans ?_⟩
  have hs : 0 ≤ xs l := budget_nn _ _
  linarith [mul_le_mul ht hx hs (hs.trans hx)]

end G

end TriangularRates
