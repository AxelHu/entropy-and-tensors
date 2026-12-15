import DiagonalDimension.Interpolation
import DiagonalDimension.SquareBounds

/-! Almost-sure local dimension from the finite prefix coupling, without invoking a dimension formula. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

open Metric MeasureTheory Filter Topology

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I] {R : ℕ} {ν : Measure (I → ℝ)}

variable [LinearOrder I] [IsProbabilityMeasure ν]

lemma bracket (sep : D.Separate) (hm : Monotone D.chi) (hc : D.Coupled D.radius ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ z ∂ν, ∀ᶠ r in 𝓝[>] (0:ℝ),
      D.dim - ε < localSlope ν z r ∧ localSlope ν z r < D.dim + ε := by
  obtain ⟨d,hd,hz⟩ := D.square_bounds sep hm hc (a:=D.dim-ε/2) (b:=D.dim+ε/2)
    (by linarith) (by linarith)
  filter_upwards [hz] with z hz'
  exact interpolate ν z (by linarith) (by linarith) hd (by unfold widen; positivity) hz'

theorem local_law (sep : D.Separate) (hm : Monotone D.chi) (hc : D.Coupled D.radius ν) :
    ∀ᵐ z ∂ν, Tendsto (localSlope ν z) (𝓝[>] 0) (𝓝 D.dim) := by
  have h := ae_all_iff.mpr (fun k : ℕ => D.bracket sep hm hc (ε:=1/((k:ℝ)+1)) (by positivity))
  filter_upwards [h] with z hz
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr ha)
    filter_upwards [hz k] with r hr
    exact lt_trans (by linarith only [hk]) hr.1
  · obtain ⟨k,hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hb)
    filter_upwards [hz k] with r hr
    exact lt_trans hr.2 (by linarith only [hk])

end DIFS

end DiagonalDimension
