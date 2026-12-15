import DiagonalDimension.AverageEvents
import DiagonalDimension.LogMesh

/-! Interpolate the estimates for open balls to all sufficiently small positive radii. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

open Metric MeasureTheory Filter Topology

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
variable (ν : Measure X) [IsProbabilityMeasure ν] (z : X)

def localSlope (r : ℝ) := Real.log (ν.real (ball z r)) / Real.log r

lemma interpolate {u a b v d K : ℝ} (hu : u < a) (hv : b < v) (hd : 0 < d) (hK : 0 < K)
    (h : ∀ᶠ n : ℕ in atTop,
      ν.real (ball z (Real.exp (-(n^2*d)))) ≤ Real.exp (-(n^2*(a*d))) ∧
      Real.exp (-(n^2*(b*d))) ≤ ν.real (ball z (K * Real.exp (-(n^2*d))))) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), u < localSlope ν z r ∧ localSlope ν z r < v := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have he := (tendsto_nat_floor_atTop.comp (log_mesh hd)).eventually (eventually_ge_atTop N)
  have hr' : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  have hu' : ∀ᶠ r in 𝓝[>] (0:ℝ), r < 1 :=
    (gt_mem_nhds zero_lt_one : Set.Iio (1:ℝ) ∈ 𝓝 0).filter_mono nhdsWithin_le_nhds
  filter_upwards [he,hr',hu',(log_mesh hd).eventually (mesh_rates hu hv hd),
    (log_mesh hd).eventually (mesh_scales hK hd)] with r hn hr hr₁ hm hs
  let n := ⌊logMesh d r⌋₊
  have h₀ : N ≤ n := hn
  have h₁ := (hN n h₀).1
  have h₂ := (hN (n+2) (by omega)).2
  rw [Nat.cast_add,Nat.cast_ofNat] at h₂
  rw [log_depth hd hr hr₁,neg_neg,Real.exp_log hr] at hs
  rw [log_depth hd hr hr₁] at hm
  have ha := (measureReal_mono (μ:=ν) (ball_subset_ball (x:=z) hs.2)).trans h₁
  have hb := h₂.trans (measureReal_mono (μ:=ν) (ball_subset_ball (x:=z) hs.1))
  have hp := (Real.exp_pos _).trans_le hb
  have hl := (Real.log_le_iff_le_exp hp).mpr ha
  have hh := (Real.le_log_iff_exp_le hp).mpr hb
  have hs' := Real.log_neg hr hr₁
  rw [localSlope,lt_div_iff_of_neg hs',div_lt_iff_of_neg hs']
  unfold n at *
  constructor <;> linarith only [hl,hh,hm]

end DiagonalDimension
