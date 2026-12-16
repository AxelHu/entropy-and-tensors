import RareCylinders.Successor
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Closure of the order/precision induction, accounting for the union at each level. -/
open Finset
namespace RareCylinders
set_option maxHeartbeats 1200000

/-- A uniform envelope may be reduced to the largest of the finitely many
restart or derivative bounds, times the number of tests. -/
theorem descent {C U K c : ℝ} {D P : ℕ} (hc : 0 ≤ C) (hu : 0 ≤ U)
    (hk : 0 < K) (hr : 0 < c) (hp : 2*C+2 ≤ (P:ℝ))
    (hd : P ≤ D) (hp' : 4 ≤ P) (f : ℕ → ℝ → ℝ → ℝ)
    (base : ℕ) (hb : 1 ≤ base) (hb' : 2*C ≤ base)
    (init : ∀ (j : ℕ) (Q T : ℝ), 0 < j → j ≤ base → 0 ≤ Q → K*(j:ℝ)^D*(Q+U*j^2) ≤ T →
      f j Q T ≤ Real.exp (-c * (T/(j:ℝ)^P)))
    (split : ∀ (j : ℕ) (Q T : ℝ), base < j → 0 ≤ Q → K*(j:ℝ)^D*(Q+U*j^2) ≤ T →
      ∃ (h : ℕ) (R S : ℝ), Call C U j Q T h R S ∧
        f j Q T ≤ Real.exp (c / j * (T/(j:ℝ)^P)) * f h R S)
    (j : ℕ) (Q T : ℝ) (hj : 0 < j) (hq : 0 ≤ Q) (fit : K*(j:ℝ)^D*(Q+U*j^2) ≤ T) :
    f j Q T ≤ Real.exp (-c * (T/(j:ℝ)^P)) := by
  induction j using Nat.strong_induction_on generalizing Q T with
  | h j ih =>
    by_cases hy : j ≤ base
    · exact init j Q T hj hy hq fit
    have hj' : 1 < j := by omega
    have hs : 2*C ≤ j := hb'.trans (by exact_mod_cast (show base ≤ j by omega))
    obtain ⟨h,R,S,ch,ha⟩ := split j Q T (by omega) hq fit
    obtain ⟨hh,hlt,hR,hS,rate⟩ := call_invariant hj' hc hs hp hd hp' hq hu hk fit ch
    have next := ih h hlt R S hh hR hS
    refine (ha.trans (mul_le_mul_of_nonneg_left next (Real.exp_pos _).le)).trans ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    rw [div_eq_mul_one_div c (j:ℝ)]
    linarith only [mul_le_mul_of_nonneg_left rate hr.le]

end RareCylinders
