import SimilaritySlices.Packets
import SimilaritySlices.Dilated
import SimilaritySlices.PointSlices

/-! A fiber receives the excess over the quotient exact-map entropy rate. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

open Metric MeasureTheory Filter Topology
variable [MeasurableSpace E] [BorelSpace E]

open Real
open Submodule
variable (V : Submodule ℝ E) (h : D.Stable V)

theorem slice_below {X : Set E} (hc : IsCompact X) (he : ∀ᵐ x ∂D.measure, x ∈ X)
    {b : ℝ} (hb : 0 < b) (hgap : b + (D.down V h).rate / D.chi < D.dim) :
    ∀ᵐ x ∂D.measure, ENNReal.ofReal b ≤ dimH (X ∩ out V ⁻¹' {out V x}) := by
  let Q := D.down V h
  have hq : 0 ≤ Q.rate / D.chi := Q.dim_nn.trans Q.dim_exact
  obtain ⟨θ,hθ,hθ'⟩ := exists_between (lt_sub_iff_add_lt.mpr hgap)
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_sub_iff_add_lt.mp hθ')
  have ha₀ : 0 < a := by change θ + Q.rate / D.chi < a at ha; linarith
  obtain ⟨m,hd,hm⟩ := D.upper_block V h (b:=finrank ℝ V + (a-θ)) (by linarith only [ha])
  let d := m*D.chi-1
  have hr : Q.exactH m + 1 < (a-θ)*d := by
    simpa only [add_sub_cancel_left] using hm
  obtain ⟨C,ν,hC,hν,hl,hj⟩ := D.sliced_packets V h hc he m
  have hs : Summable (fun i : ℕ => C / ((i^2:ℕ):ℝ)) := by
    simpa only [Nat.cast_pow,mul_one_div] using
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left C
  refine ae_fiber_core (out V).continuous hc he hb hθ hd (fun i => ν (i^2))
    (fun i => hν _) hs (fun i => by positivity) (fun i => hl _) ?_
  have hu : 0 < diam X + 2 := by linarith [Metric.diam_nonneg (s:=X)]
  filter_upwards [D.dilated_lower ha' ha₀ hd hu] with x hx
  filter_upwards [hx,eventually_gt_atTop (0:ℕ)] with i hi hi₀ z hz S hS
  have hjs := hj (i^2) (by positivity) x z
  rw [Nat.cast_pow] at hjs
  refine (hjs hz S hS).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  refine (mul_le_mul_of_nonneg_right hi (exp_pos _).le).trans ?_
  rw [←exp_add,exp_le_exp]
  change -((i:ℝ)^2*(a*d)) + (i:ℝ)^2*(Q.exactH m+1) ≤ -((i:ℝ)^2*(θ*d))
  linarith only [mul_le_mul_of_nonneg_left hr.le (sq_nonneg (i:ℝ))]


end SIFS

end SimilarityDimension
