import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! The two deterministic estimates in the simultaneous splitting
argument, Section 3. Place weights are absorbed into the four profiles. -/
namespace GuardedWords
open Finset

/-- A majorant for the absolute value of the difference of two suffixes. -/
noncomputable def tailCost : List (ℝ × ℝ) → ℝ
  | [] => 0
  | (x,r) :: t => x + r * tailCost t

theorem guard_tail {l : List (ℝ × ℝ)}
    (h : ∀ p ∈ l, p.1 ≤ 1/2 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1/2) : tailCost l ≤ 1 := by
  induction l with
  | nil => simp [tailCost]
  | cons p t ih =>
    obtain ⟨x,r⟩ := p
    obtain ⟨hx,hr,hub⟩ := h (x,r) (by simp)
    change x ≤ 1/2 at hx
    change 0 ≤ r at hr
    change r ≤ 1/2 at hub
    have ht := ih (by intro p hp; exact h p (by simp [hp]))
    rw [tailCost]
    linarith [mul_le_mul_of_nonneg_left ht hr]

/-- A surviving first difference has a fixed exterior budget C.
Cancellation by any later sequence would give the better estimate
on the guarded places. The product formula then rules it out. -/
theorem first_difference {ι : Type*} (S : Finset ι)
    (β Δ cost gain : ι → ℝ) (n C : ℝ)
    (drift : ∑ v ∈ S, β v = 0)
    (product : ∑ v ∈ S, Δ v ≤ C)
    (surplus : C + ∑ v ∈ S, cost v < ∑ v ∈ S, gain v)
    (protect : ∀ v ∈ S, 0 < β v → 0 < gain v)
    (base : ∀ v ∈ S, n * min 0 (β v) ≤ Δ v + cost v) :
    ∃ v ∈ S, 0 < gain v ∧ Δ v + cost v < n * β v + gain v := by
  by_contra! hc
  have hu : ∑ v ∈ S, (n*β v+gain v) ≤ ∑ v ∈ S, (Δ v+cost v) := by
    refine sum_le_sum ?_
    intro v hv
    rcases lt_or_ge 0 (gain v) with hg | hg
    · exact hc v hv hg
    · have hβ : β v ≤ 0 := le_of_not_gt (fun h => hg.not_gt (protect v hv h))
      have hh := base v hv
      rw [min_eq_right hβ] at hh
      linarith
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,drift] at hu
  linarith

end GuardedWords
