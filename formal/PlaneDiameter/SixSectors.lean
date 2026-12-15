import PlaneDiameter.Support

/-! Partition the circle into the six sectors exposed by the three corners or their opposite rays. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

lemma choose_arc (a : ℝ) :
    ∃ j : Fin 3, ∃ t : ℝ, |t| ≤ π/6 ∧
      (turn a = turn (-(center j+t)) ∨ turn a = -turn (-(center j+t))) := by
  obtain ⟨s,⟨hl,hu⟩,ha⟩ := turn_period.exists_mem_Ico (by positivity) (-a) (-(π/6))
  have he : turn a = turn (-s) := by
    apply mul_left_cancel₀ (show turn (-a) ≠ 0 by simp [turn])
    rw [mul_comm (turn (-a)) (turn a),unrotate,ha,unrotate]
  rw [he]
  have pair (j : Fin 3) (h : |s-center j| ≤ π/6) : ∃ t : ℝ, |t| ≤ π/6 ∧
      (turn (-s) = turn (-(center j+t)) ∨ turn (-s) = -turn (-(center j+t))) :=
    ⟨s-center j,h,Or.inl (by rw [add_sub_cancel])⟩
  rcases le_total s (π/6) with h₀|h₀
  · exact ⟨0,pair _ (by norm_num [center,abs_le]; exact ⟨hl,h₀⟩)⟩
  rcases le_total s (π/2) with h₁|h₁
  · refine ⟨2,s-π/3,?_,Or.inr ?_⟩
    · rw [abs_le]; constructor <;> linarith
    · rw [←turn_opp]
      congr 1
      norm_num [center]
      ring
  rcases le_total s (5*π/6) with h₂|h₂
  · refine ⟨1,pair _ ?_⟩
    norm_num [center,abs_le]
    constructor <;> linarith
  rcases le_total s (7*π/6) with h₃|h₃
  · refine ⟨0,s-π,?_,Or.inr ?_⟩
    · rw [abs_le]; constructor <;> linarith
    · rw [show -s = -(center 0+(s-π))-2*π+π by norm_num [center]; ring,
        turn_opp, turn_period.sub_eq]
  rcases le_total s (3*π/2) with h₄|h₄
  · refine ⟨2,pair _ ?_⟩
    norm_num [center,abs_le]
    constructor <;> linarith
  · refine ⟨1,s-5*π/3,?_,Or.inr ?_⟩
    · rw [abs_le]; constructor <;> linarith
    · rw [show -s = -(center 1+(s-5*π/3))-2*π+π by norm_num [center]; ring,
        turn_opp, turn_period.sub_eq]

lemma directional {x y : ℂ} (hx : x ∈ reuleaux) (hy : y ∈ reuleaux) (a : ℝ) :
    (turn a * (x-y)).re ≤ 1 := by
  have aux {z w : ℂ} (hz : z ∈ reuleaux) (hw : w ∈ reuleaux) (j : Fin 3) {t : ℝ}
      (ht : |t| ≤ π/6) : (turn (-(center j+t)) * (z-w)).re ≤ 1 := by
    have hl := ray_re (-(center j+t)) (z-vertex j)
    rw [← dist_eq_norm] at hl
    rw [show z-w=(z-vertex j)-(w-vertex j) by abel,mul_sub,sub_re]
    linarith [normal hw j ht,hz j]
  obtain ⟨j,t,ht,he|he⟩ := choose_arc a
  · rw [he]; exact aux hx hy j ht
  · rw [he,neg_mul,← mul_neg,neg_sub]; exact aux hy hx j ht

theorem unit_diameter (x : ℂ) (hx : x ∈ reuleaux) (y : ℂ) (hy : y ∈ reuleaux) : dist x y ≤ 1 := by
  have h := directional hx hy (-(x-y).arg)
  rw [polar,ofReal_re,←dist_eq_norm] at h
  exact h
