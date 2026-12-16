import ParabolicLayers.Cover
import ParabolicLayers.Balance
import ParabolicLayers.SmallBalls

/-! Both local dimension limits, and upper and lower Hausdorff dimensions. -/

noncomputable section
namespace ParabolicLayers
open Finset Metric MeasureTheory Filter Topology
open scoped Classical

open DiagonalDimension

lemma line_cover (n : ℕ) :
    ∀ᵐ x ∂marginal, ∃ i : Rows n, x ∈ ball (pivot i) (4*mesh n) := by
  apply (ae_map_iff measurable_fst.aemeasurable ?_).mpr
  · filter_upwards [strip] with p hp
    obtain ⟨i,_,_,hh⟩ := find_row hp.1.1 hp.1.2 n
    refine ⟨i,mem_ball.mpr ?_⟩
    rw [Real.dist_eq]
    linarith [mesh_pos n]
  · rw [Set.setOf_exists]
    exact MeasurableSet.iUnion (fun _ => measurableSet_ball)

theorem plane_local :
    ∀ᵐ p ∂μ, Tendsto (localSlope μ p) (𝓝[>] 0) (𝓝 (3/2)) := by
  refine balance μ (ι:= fun n => Rows n × Bits n) (fun _ => centre) (A:=8)
    (by norm_num) ?_ ?_ plane_cover plane_light
  · rw [show (8:ℝ) = 2^3 by norm_num,show (4:ℝ) = 2^2 by norm_num,
      Real.log_pow,Real.log_pow]
    norm_num
    ring
  · intro n
    rw [Fintype.card_prod,Fintype.card_fin,card_bits]
    push_cast
    rw [←mul_pow]
    norm_num

theorem line_local :
    ∀ᵐ x ∂marginal, Tendsto (localSlope marginal x) (𝓝[>] 0) (𝓝 1) := by
  refine balance marginal (ι:=Rows) (fun _ => pivot) (A:=4)
    (by norm_num) (by ring) ?_ line_cover line_light
  intro n
  simp [Rows]

def exactDim {E : Type*} [MetricSpace E] [MeasurableSpace E] (ν : Measure E) (d : ℝ) : Prop :=
  (∀ᵐ x ∂ν, Tendsto (fun r => Real.log (ν.real (ball x r)) / Real.log r)
    (𝓝[>] 0) (𝓝 d)) ∧
  (∀ T : Set E, ν T ≠ 0 → ENNReal.ofReal d ≤ dimH T) ∧
    ∃ T : Set E, MeasurableSet T ∧ ν Tᶜ = 0 ∧ dimH T = ENNReal.ofReal d

theorem plane_dimension : exactDim μ (3/2) :=
  ⟨plane_local,hausdorff_of_local μ plane_local⟩

theorem projection_dimension : exactDim (μ.map Prod.fst) 1 :=
  ⟨line_local,hausdorff_of_local marginal line_local⟩

end ParabolicLayers
