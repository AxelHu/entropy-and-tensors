import PlaneDiameter.Supremum

/-! A finite family admits a placement with closed, bounded rotation and radius parameters. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

lemma zero_case {z : ℂ} (hz : ‖z‖ ≤ 1/2) (k : Param) : z ∈ body k π := by
  have hh : radius (beta π) = 1/2 := by norm_num [radius,beta]
  refine ⟨hz.trans_eq hh.symm,fun j => (dist_triangle_right z _ 0).trans ?_⟩
  rw [dist_zero_right,dist_zero_right,opposite,norm_neg,radial,smul_norm,norm_turn,hh]
  norm_num
  linarith

lemma radius_circle {θ : ℝ} (h : θ ∈ Icc (0:ℝ) π) : radius (beta θ) ≤ 1/Real.sqrt 3 :=
  (le_abs_self _).trans (radius_up (beta_ok h))

lemma finite_fit {x : ι → ℂ} [Nonempty ι] (hx : ∀ i j, dist (x i) (x j) ≤ 1) :
    ∃ (c : ℂ) (d : ℝ), d ∈ Set.Icc (-π) π ∧ ∃ θ ∈ Set.Icc (0:ℝ) π,
    ∃ k, Triangle k ∧ ∀ i, aligned c d (x i) ∈ body k θ := by
  obtain ⟨c,r,hc⟩ := least_disk hx
  rcases le_or_gt r (1/2) with h|h
  · have hk : Triangle (fun _ => 1/3) := by
      refine ⟨fun _ => by norm_num,?_⟩
      rw [Fin.sum_univ_three]
      norm_num
    refine ⟨c,0,⟨by linarith [Real.pi_pos],Real.pi_pos.le⟩,π,
      ⟨Real.pi_pos.le,le_rfl⟩,_,hk,fun i => zero_case ?_ _⟩
    rw [aligned_norm]
    exact (hc.mem i).trans h
  obtain ⟨θ,hθ,_,k,hk,d,hd⟩ := alignment hx hc h
  obtain ⟨s,⟨hl,hu⟩,he⟩ := turn_period.exists_mem_Ico (by positivity) d (-π)
  refine ⟨c,s,⟨hl,by linarith⟩,θ,Set.Ico_subset_Icc_self hθ,k,hk,fun i => ?_⟩
  rw [aligned,←he]
  exact hd i

lemma triangle_compact : IsCompact {k | Triangle k} := by
  let s := {k : Param | ∀ j, k j ∈ Set.Icc (0:ℝ) 1}
  have hs : IsCompact s := isCompact_pi_infinite fun _ => isCompact_Icc
  have he : IsClosed {k : Param | (∑ j, k j) = 1} :=
    isClosed_eq (by fun_prop) continuous_const
  have h : {k | Triangle k} = s ∩ {k : Param | (∑ j, k j) = 1} :=
    Set.ext fun k => ⟨fun hk => ⟨unit hk,(show Triangle k from hk).sum⟩,
      fun hk => ⟨fun j => (hk.1 j).1,hk.2⟩⟩
  rw [h]
  exact hs.inter_right he
