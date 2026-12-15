import DiagonalDimension.Interpolation
import Mathlib.MeasureTheory.Measure.Support

/-! Any family between two fixed dilations gives the same logarithmic dimension. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

open Metric MeasureTheory Filter Topology

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]
variable {ν : Measure X} [IsProbabilityMeasure ν] {z : X} {d : ℝ}

lemma real_ball_pos (hz : z ∈ ν.support) {r : ℝ} (hr : 0 < r) : 0 < ν.real (ball z r) :=
  ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).mp hz _ (ball_mem_nhds _ hr)).ne'
    (measure_ne_top _ _)

lemma small_radii : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r < 1 :=
  (show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    ((gt_mem_nhds zero_lt_one : Set.Iio (1:ℝ) ∈ 𝓝 0).filter_mono nhdsWithin_le_nhds)

omit [IsProbabilityMeasure ν] in
lemma local_dilate (h : Tendsto (localSlope ν z) (𝓝[>] 0) (𝓝 d))
    {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r => Real.log (ν.real (ball z (c*r))) / Real.log r) (𝓝[>] 0) (𝓝 d) := by
  have he : Tendsto (fun r : ℝ => c*r) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,small_radii.mono fun r hr => mul_pos hc hr.1⟩
    simpa using (nhdsWithin_le_nhds (a:=0) (s:=Set.Ioi 0) |> tendsto_id.mono_right).const_mul c
  have hp : Tendsto (fun r => Real.log c / Real.log r) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atBot Real.tendsto_log_nhdsGT_zero
  have hf := (h.comp he).mul (hp.add_const 1)
  rw [zero_add,mul_one] at hf
  refine hf.congr' ?_
  filter_upwards [small_radii,he.eventually small_radii] with r hr hr'
  have h₁ := (Real.log_neg hr.1 hr.2).ne
  have h₂ := (Real.log_neg hr'.1 hr'.2).ne
  simp only [Function.comp_apply,localSlope]
  field_simp
  rw [Real.log_mul hc.ne' hr.1.ne']

lemma compare_balls (hz : z ∈ ν.support) (h : Tendsto (localSlope ν z) (𝓝[>] 0) (𝓝 d))
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (E : ℝ → Set X)
    (hs : ∀ r : ℝ, 0 < r → ball z (c*r) ⊆ E r ∧ E r ⊆ ball z (C*r)) :
    Tendsto (fun r => Real.log (ν.real (E r)) / Real.log r) (𝓝[>] 0) (𝓝 d) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (local_dilate h hC) (local_dilate h hc) ?_ ?_
  · filter_upwards [small_radii] with r hr
    have hp := (real_ball_pos hz (mul_pos hc hr.1)).trans_le (measureReal_mono (hs r hr.1).1)
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right (Real.log_le_log hp (measureReal_mono (hs r hr.1).2))
      (inv_nonpos.mpr (Real.log_neg hr.1 hr.2).le)
  · filter_upwards [small_radii] with r hr
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right (Real.log_le_log (real_ball_pos hz (mul_pos hc hr.1))
      (measureReal_mono (hs r hr.1).1)) (inv_nonpos.mpr (Real.log_neg hr.1 hr.2).le)

end DiagonalDimension
