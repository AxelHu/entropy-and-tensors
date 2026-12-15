import DiagonalDimension.Distributed
import DiagonalDimension.UpperHausdorff

/-! For exact-dimensional laws the upper and lower Hausdorff dimensions coincide. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

open Metric MeasureTheory Filter Topology
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable (ν : Measure X) [IsProbabilityMeasure ν] (S : Set X)

lemma regular_positive {d : ℝ} (hh : ∀ᵐ z ∂ν, z ∈ regularPoints ν d)
    (hs : ν S ≠ 0) : ENNReal.ofReal d ≤ dimH S := by
  by_contra! he
  obtain ⟨q,he,hq⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp he
  have hr : (q:ℝ) < d := lt_of_not_ge fun h => hq.not_ge (by
    rw [ENNReal.coe_nnreal_eq]
    exact ENNReal.ofReal_le_ofReal h)
  have h : ∀ z ∈ regularPoints ν d, ∀ᶠ r in 𝓝[>] (0:ℝ),
      ν.real (ball z r) ≤ r^(q:ℝ) := by
    rintro z ⟨hz,hz'⟩
    filter_upwards [small_radii,hz'.eventually_const_lt hr] with r h₀ h₁
    rw [localSlope,lt_div_iff_of_neg (Real.log_neg h₀.1 h₀.2)] at h₁
    rw [←Real.log_le_log_iff (real_ball_pos hz h₀.1) (Real.rpow_pos_of_pos h₀.1 _),
      Real.log_rpow h₀.1]
    exact h₁.le
  obtain ⟨U,hu,hU⟩ := uniformize _ (fun r z => ν.real (ball z r) ≤ r^(q:ℝ)) h
  have hc : ν S ≤ ν (⋃ n, S ∩ U n) := by
    apply measure_mono_ae
    filter_upwards [hh] with x hx
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (hu hx)
    exact fun hS => Set.mem_iUnion.mpr ⟨n,hS,hn⟩
  have hv : ∃ n, ν (S ∩ U n) ≠ 0 := by
    by_contra! hn
    exact hs (nonpos_iff_eq_zero.mp (hc.trans_eq (measure_iUnion_null hn)))
  obtain ⟨n,hn⟩ := hv
  apply he.not_ge
  refine le_trans (light_dimension ν (S ∩ U n) hn ?_) (dimH_mono Set.inter_subset_left)
  filter_upwards [hU n] with r hr
  exact fun x hx => hr x hx.2

theorem hausdorff_of_local [SecondCountableTopology X] {d : ℝ}
    (h : ∀ᵐ z ∂ν, Tendsto (localSlope ν z) (𝓝[>] 0) (𝓝 d)) :
    (∀ T : Set X, ν T ≠ 0 → ENNReal.ofReal d ≤ dimH T) ∧
    ∃ T : Set X, MeasurableSet T ∧ ν Tᶜ = 0 ∧ dimH T = ENNReal.ofReal d := by
  have hh : ∀ᵐ z ∂ν, z ∈ regularPoints ν d := by
    filter_upwards [h,Measure.support_mem_ae (μ:=ν)] with z hz hs
    exact ⟨hs,hz⟩
  have hl := fun T => regular_positive ν T hh
  let W := toMeasurable ν (regularPoints ν d)ᶜ
  have hn : ν W = 0 := (measure_toMeasurable _).trans (ae_iff.mp hh)
  have hw : MeasurableSet W := measurableSet_toMeasurable _ _
  have hw' : ν Wᶜ ≠ 0 := by
    intro hw₀
    have he := measure_union_null hn hw₀
    simp at he
  have hsub : Wᶜ ⊆ regularPoints ν d := by
    intro z hz
    exact of_not_not (fun hn' => hz (subset_toMeasurable ν _ hn'))
  exact ⟨hl,Wᶜ,hw.compl,by rwa [compl_compl],
    le_antisymm ((dimH_mono hsub).trans (regular_upper ν d)) (hl _ hw')⟩

end DiagonalDimension
