import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! The conditional switch estimate used in the hyperplane game. -/
namespace SparseSwitches
open Finset

/-- A mass-preserving flip inside a cell separates the scalar products.
At most half the mass of the cell can lie in the thin strip. -/
theorem switch_bound {ι : Type*} (cell : Finset ι) (flip : ι → ι)
    (w F : ι → ℝ) (b r : ℝ)
    (hc : ∀ i ∈ cell, flip i ∈ cell)
    (hinv : ∀ i ∈ cell, flip (flip i) = i)
    (hp : ∀ i ∈ cell, 0 ≤ w i)
    (hw : ∀ i ∈ cell, w (flip i) = w i)
    (sep : ∀ i ∈ cell, 2*r < |F i - F (flip i)|) :
    2*(∑ i ∈ cell with |F i-b| ≤ r, w i) ≤ ∑ i ∈ cell, w i := by
  let G (i : ι) : ℝ := if |F i-b| ≤ r then w i else 0
  have rev : ∑ i ∈ cell, G (flip i) = ∑ i ∈ cell, G i := by
    refine sum_bij (fun i _ => flip i) hc ?_ ?_ (by intros; rfl)
    · intro x hx y hy h
      exact (hinv x hx).symm.trans ((congrArg flip h).trans (hinv y hy))
    · intro y hy
      exact ⟨flip y,hc y hy,hinv y hy⟩
  have bound (i : ι) (hi : i ∈ cell) : G i + G (flip i) ≤ w i := by
    unfold G
    rw [hw i hi]
    split
    · rename_i h
      have he : ¬ |F (flip i)-b| ≤ r := by
        intro e
        have hh := abs_le.mp h
        have ee := abs_le.mp e
        exact (sep i hi).not_ge (abs_le.mpr ⟨by linarith,by linarith⟩)
      rw [if_neg he,add_zero]
    · split <;> linarith [hp i hi]
  have hh := sum_le_sum bound
  rw [sum_add_distrib,rev] at hh
  rw [sum_filter,two_mul]
  exact hh

/-- The thickening paid for an entire discarded child remains inside
the strip tested on its parent. -/
theorem child_cost (c d β R δ : ℝ) (hr : 0 < R)
    (h : (2*c+d)*β < δ) :
    c*(β*R)+c*(β*R)+d*(β*R) < δ*R := by
  linarith [mul_lt_mul_of_pos_right h hr]

end SparseSwitches
