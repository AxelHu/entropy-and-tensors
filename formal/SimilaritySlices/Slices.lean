import SimilaritySlices.Below

/-! The probability version of full-dimensional slicing, for every minimizing invariant space. -/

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

theorem exact_slice_lower {X : Set E} (hc : IsCompact X) (he : ∀ᵐ x ∂D.measure, x ∈ X) :
    ∀ᵐ x ∂D.measure, ENNReal.ofReal (D.dim - (D.down V h).rate / D.chi) ≤
      dimH {z ∈ X | z - x ∈ V} := by
  let u := D.dim - (D.down V h).rate / D.chi
  let r (i : ℕ) := u - 1/((i:ℝ)+1)
  have ht : Tendsto r atTop (𝓝 u) := by
    simpa only [r,sub_zero] using tendsto_const_nhds (x:=u) |>.sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hs (i : ℕ) :
      ∀ᵐ x ∂D.measure, ENNReal.ofReal (r i) ≤ dimH (X ∩ out V ⁻¹' {out V x}) := by
    rcases le_or_gt (r i) 0 with hi|hi
    · rw [ENNReal.ofReal_of_nonpos hi]
      exact Eventually.of_forall fun _ => bot_le
    refine D.slice_below V h hc he hi ?_
    rw [← lt_sub_iff_add_lt]
    exact sub_lt_self u (by positivity : (0:ℝ) < 1/((i:ℝ)+1))
  filter_upwards [ae_all_iff.mpr hs] with x hx
  have hh : {z ∈ X | z - x ∈ V} = X ∩ out V ⁻¹' {out V x} := by
    ext z
    simp only [Set.mem_setOf_eq, ←out_zero V, map_sub, sub_eq_zero, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_singleton_iff]
  rw [hh]
  exact le_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht) hx

omit [MeasurableSpace E] [BorelSpace E] in
theorem slice_upper (X : Set E) (x : E) :
    dimH {z ∈ X | z - x ∈ V} ≤ finrank ℝ V := by
  let f (v : V) := (v:E) + x
  have hi : Isometry f := by
    rw [isometry_iff_dist_eq]
    intro u v
    exact dist_add_right _ _ _
  have hs : {z ∈ X | z - x ∈ V} ⊆ f '' Set.univ := by
    intro z hz
    exact ⟨⟨z-x,hz.2⟩,trivial,sub_add_cancel _ _⟩
  exact (dimH_mono hs).trans_eq ((hi.dimH_image _).trans (Real.dimH_univ_eq_finrank V))

theorem full_slices {X : Set E} (hc : IsCompact X) (he : ∀ᵐ x ∂D.measure, x ∈ X)
    (hv : D.dim = finrank ℝ V + (D.down V h).rate / D.chi) :
    ∀ᵐ x ∂D.measure, dimH {z ∈ X | z - x ∈ V} = finrank ℝ V := by
  filter_upwards [D.exact_slice_lower V h hc he] with x hx
  rw [hv,add_sub_cancel_right, ENNReal.ofReal_natCast] at hx
  exact le_antisymm (slice_upper V X x) hx


end SIFS

end SimilarityDimension
