import PlaneDiameter.Placement

/-! Compactness passes the three-disk enclosure to arbitrary planar sets; no compactness of the input is needed. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

abbrev Bundle := ℂ × ℝ × ℝ × ℝ × Param

def model (o : ℂ) : Set Bundle :=
  Metric.closedBall o 1 ×ˢ Set.Icc (-π) π ×ˢ Set.Icc (0:ℝ) π ×ˢ
    Set.Icc (0:ℝ) 1 ×ˢ {k | Triangle k}

def fitting (z : ℂ) : Set Bundle :=
  {p | dist p.1 z ≤ p.2.2.2.1} ∩
  {p | 2 * p.2.2.2.1 * Real.cos (beta p.2.2.1) = 1} ∩
  ⋂ j, {p | dist (aligned p.1 p.2.1 z)
    (-spoke (angle p.2.2.2.2 p.2.2.1 j) p.2.2.2.1) ≤ 1}

lemma fitting_compact (o : ℂ) : IsCompact (model o) :=
  (isCompact_closedBall o 1).prod (isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod triangle_compact)))

lemma fitting_closed (z : ℂ) : IsClosed (fitting z) := by
  unfold fitting aligned spoke angle slope turn beta
  refine IsClosed.inter (IsClosed.inter (isClosed_le ?_ ?_) (isClosed_eq ?_ continuous_const))
    (isClosed_iInter fun i => isClosed_le ?_ continuous_const) <;> fun_prop

lemma observe {o : ℂ} {c : ℂ} {d θ r : ℝ} {k : Param} {z : ℂ}
    (hp : (c,d,θ,r,k) ∈ model o) (ha : (c,d,θ,r,k) ∈ fitting z) :
    aligned c d z ∈ body k θ := by
  have hb := beta_ok (show θ∈Set.Icc (0:ℝ) π from hp.2.2.1)
  have h : 2*r*Real.cos (beta θ) = 1 := ha.1.2
  have e : r = radius (beta θ) := by
    apply mul_right_cancel₀ (by linarith [cos_near hb] : Real.cos (beta θ) ≠ 0)
    linarith [radius_id hb]
  refine ⟨?_,fun i => ?_⟩
  · rw [aligned_norm,←e]
    exact ha.1.1
  · rw [opposite,radial,Complex.real_smul,←e]
    exact Set.mem_iInter.mp ha.2 i

lemma bundle_fit {x : ι → ℂ} (o : ι) (hx : ∀ i j, dist (x i) (x j) ≤ 1) :
    ∃ p ∈ model (x o), ∀ i, p ∈ fitting (x i) := by
  letI : Nonempty ι := ⟨o⟩
  obtain ⟨c,d,hd,θ,hθ,k,hk,hm⟩ := finite_fit hx
  have hr := radius_range (beta_ok hθ)
  have hh (i) : dist c (x i) ≤ radius (beta θ) := by
    rw [←aligned_norm c d]
    exact (hm i).1
  refine ⟨(c,d,θ,radius (beta θ),k),⟨Metric.mem_closedBall.mpr
    ((hh o).trans (by linarith)),hd,hθ,⟨?_,?_⟩,hk⟩,?_⟩
  · exact (by linarith : 0 ≤ radius (beta θ))
  · exact (by linarith : radius (beta θ) ≤ 1)
  · intro i
    refine ⟨⟨hh i,radius_id (beta_ok hθ)⟩, Set.mem_iInter.mpr fun j => ?_⟩
    have he := (hm i).2 j
    rw [opposite,radial,Complex.real_smul] at he
    exact he
