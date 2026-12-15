import PlaneDiameter.Arcs

/-! Coherent velocity over the entire trace, including zero-length arcs. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

lemma moving_radial {θ μ w s : ℝ}
    (ht : phase (beta θ)) (hu : phase (beta μ)) (hw : |w| ≤ s) (a : ℝ) :
    ‖radial (a+w*μ) (beta μ) - radial (a+w*θ) (beta θ) -
         (μ-θ) • vel (a+w*θ) (beta θ) w‖ ≤
      (29/50*s^2/2+s/18+3/200)*(μ-θ)^2 := by
  exact radial_est ht hu (by ring) (by unfold beta; ring) hw

lemma trace_move {θ : ℝ} {k : Param} {z : ℂ}
    (ht : phase (beta θ)) (hk : Triangle k) (hz : z ∈ trace k θ) :
    ∃ (v : ℂ) (f : ℝ → ℂ), (∀ μ, f μ ∈ trace k μ) ∧
      ∀ μ, phase (beta μ) → ‖f μ-z-(μ-θ) • v‖ ≤ 1/5 * (μ-θ)^2 := by
  obtain ⟨j,t,⟨h,rfl⟩|⟨h,rfl⟩⟩ := hz
  · let a := center j + t*π/6
    let w := innerSlope k j t
    let m := slope k j
    let s := spin (a+w*θ) w
    let c := vel (center j+m*θ) (beta θ) m
    refine ⟨s-c,xArc k j t,fun μ => ⟨j,t,Or.inl ⟨h,rfl⟩⟩,?_⟩
    intro μ hu
    have he := effect (a+w*θ) (a+w*μ) w (μ-θ) (by ring)
    have hh := pow_le_pow_left₀ (abs_nonneg _) (inner_small hk j h) 2
    rw [sq_abs] at hh
    have hl : ‖turn (a+w*μ) - turn (a+w*θ) - (μ-θ) • s‖ ≤ (μ-θ)^2/8 := by
      apply he.trans
      rw [mul_pow]
      linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg (μ-θ))]
    have hr := moving_radial ht hu (slope_small hk j) (center j)
    have id : xArc k j t μ - xArc k j t θ - (μ-θ) • (s-c) =
        (turn (a+w*μ) - turn (a+w*θ) - (μ-θ) • s) -
        (radial (center j+m*μ) (beta μ) - radial (center j+m*θ) (beta θ) -
          (μ-θ) • c) := by
      unfold xArc a w m
      module
    rw [id]
    exact (norm_sub_le _ _).trans ((add_le_add hl hr).trans (by linarith [sq_nonneg (μ-θ)]))
  · refine ⟨vel (center j+π/3+outer k j t*θ) (beta θ) (outer k j t),
      yArc k j t,fun μ => ⟨j,t,Or.inr ⟨h,rfl⟩⟩,?_⟩
    intro μ hu
    exact (moving_radial ht hu (outer_small hk j h) (center j+π/3)).trans
      (by linarith [sq_nonneg (μ-θ)])
