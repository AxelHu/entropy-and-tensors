import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A flat-step primitive with quantitative quadratic heights. -/
open Finset
namespace Staircase
set_option maxHeartbeats 1200000

open Metric MeasureTheory
noncomputable section

/-- Slow ratio. -/
def r : ℝ := 1/16
/-- Fast ratio. -/
def b : ℝ := r^3

lemma r_pos : 0 < r := by norm_num [r]
lemma r_lt : r < 1 := by norm_num [r]
lemma b_pos : 0 < b := by norm_num [b,r]

/-- The closed plateaux where the derivative must vanish. -/
def rest : Set ℝ := {x | x ≤ 0 ∨ 1 ≤ x ∨ ∃ n : ℕ, r^n/2 ≤ x ∧ x ≤ r^n}
def vel (x : ℝ) := infDist x rest
def stair (x : ℝ) := ∫ y in (0:ℝ)..x, vel y

lemma vel_lip : LipschitzWith 1 vel := lipschitz_infDist_pt rest
lemma vcont : Continuous vel := vel_lip.continuous
lemma vpos (x : ℝ) : 0 ≤ vel x := infDist_nonneg
lemma vzero {x : ℝ} (hx : x ∈ rest) : vel x = 0 := infDist_zero_of_mem hx

lemma vsmall {x : ℝ} (hx : 0 ≤ x) : vel x ≤ x := by
  have h : (0:ℝ) ∈ rest := Or.inl le_rfl
  simpa [vel,Real.dist_eq,abs_of_nonneg hx] using (infDist_le_dist_of_mem (x:=x) h)

lemma vle (x : ℝ) : vel x ≤ 1 := by
  by_cases hz : x ≤ 0
  · rw [vzero (Or.inl hz)]
    norm_num
  by_cases hh : 1 ≤ x
  · rw [vzero (Or.inr (Or.inl hh))]
    norm_num
  exact le_trans (vsmall (le_of_not_ge hz)) (le_of_not_ge hh)

lemma vlarge (n : ℕ) {x : ℝ} (hl : r^n/4 ≤ x) (hu : x ≤ 3*r^n/8) :
    r^n/8 ≤ vel x := by
  have hp := pow_pos r_pos n
  have hc := pow_le_one₀ r_pos.le r_lt.le (n:=n)
  by_contra! bad
  obtain ⟨z,hz,hd⟩ := (infDist_lt_iff (s:=rest) (x:=x)
      ⟨0,Or.inl le_rfl⟩).mp bad
  rw [Real.dist_eq,abs_lt] at hd
  rcases hz with hz | hz | ⟨j,hj,hj'⟩
  · linarith
  · linarith
  rcases le_or_gt j n with h|h
  · have := pow_le_pow_of_le_one r_pos.le r_lt.le h
    linarith
  · have he := pow_le_pow_of_le_one r_pos.le r_lt.le (Nat.succ_le_of_lt h)
    rw [pow_succ] at he
    have er : r = 1/16 := rfl
    rw [show r^n*r = r^n*(1/16) by rw [← er]] at he
    linarith

lemma stair_deriv (x : ℝ) : HasDerivAt stair (vel x) x :=
  intervalIntegral.integral_hasDerivAt_right (vcont.intervalIntegrable _ _)
    (vcont.stronglyMeasurable.stronglyMeasurableAtFilter) vcont.continuousAt

lemma stair_lip : LipschitzWith 1 stair := by
  refine lipschitzWith_of_nnnorm_deriv_le (fun x => (stair_deriv x).differentiableAt) ?_
  intro x
  rw [(stair_deriv x).deriv]
  change ‖vel x‖ ≤ ((1 : NNReal) : ℝ)
  simpa [Real.norm_eq_abs,abs_of_nonneg (vpos x)] using vle x
end

end Staircase
