import DiagonalDimension.Net

/-! A finite Hausdorff measure bound from uniformly heavy balls. -/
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

omit [MeasurableSpace X] [BorelSpace X] in
lemma diameter_double (x : X) (r : ℝ) :
    ediam (ball x (2*r)) ≤ ENNReal.ofReal (4*r) := by
  refine ediam_le fun a ha b hb => ?_
  rw [edist_dist]
  apply ENNReal.ofReal_le_ofReal
  have h := mem_ball.mp hb
  rw [dist_comm] at h
  linarith only [dist_triangle a x b,mem_ball.mp ha,h]

omit [MeasurableSpace X] [BorelSpace X] in
lemma net_expense (U : Finset X) {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d)
    (h : (U.card:ℝ)*r^d ≤ 1) :
    (∑ u : U, ediam (ball (u:X) (2*r)) ^ d) ≤ ENNReal.ofReal ((4:ℝ)^d) := by
  refine (sum_le_sum (s:= (univ : Finset ↥U)) (fun u _ => ENNReal.rpow_le_rpow
    (diameter_double (u:X) r) hd)).trans ?_
  rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hd,←ENNReal.ofReal_natCast,
    ←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [Real.mul_rpow (by positivity) hr.le,mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) h

lemma heavy_dimension {d : ℝ≥0}
    (h : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x ∈ S, r^(d:ℝ) ≤ ν.real (ball x r)) :
    dimH S ≤ d := by
  have he : ∀ r : ℝ, ∃ U : Finset X,
      (0 < r ∧ ∀ x ∈ S, r^(d:ℝ) ≤ ν.real (ball x r)) →
      (U.card:ℝ)*r^(d:ℝ) ≤ 1 ∧ S ⊆ ⋃ u : U, ball (u:X) (2*r) := by
    intro r
    by_cases hc : 0 < r ∧ ∀ x ∈ S, r^(d:ℝ) ≤ ν.real (ball x r)
    · obtain ⟨U,hU⟩ := finite_net ν S (Real.rpow_pos_of_pos hc.1 _) hc.1 hc.2
      exact ⟨U,fun _ => hU⟩
    exact ⟨∅,fun ht => (hc ht).elim⟩
  choose U hU using he
  have hr : Tendsto (fun r : ℝ => ENNReal.ofReal (4*r)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal ((show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)
      from tendsto_id.mono_right nhdsWithin_le_nhds).const_mul 4)
  apply dimH_le_of_hausdorffMeasure_ne_top
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (b:=ENNReal.ofReal ((4:ℝ)^(d:ℝ))) ?_
  refine (Measure.hausdorffMeasure_le_liminf_sum (ι:=fun r => ↥(U r)) d S _ hr
    (fun r u => ball (u:X) (2*r)) (Eventually.of_forall fun r u =>
      diameter_double (u:X) r) ?_).trans ?_
  · filter_upwards [h,small_radii] with r hs ht
    exact (hU r ⟨ht.1,hs⟩).2
  · refine liminf_le_of_frequently_le ?_
    apply Eventually.frequently
    filter_upwards [h,small_radii] with r hs ht
    exact net_expense _ ht.1 d.2 (hU r ⟨ht.1,hs⟩).1

end DiagonalDimension
