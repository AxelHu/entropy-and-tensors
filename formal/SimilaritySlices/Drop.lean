import SimilaritySlices.Natural
import SimilaritySlices.Attractor
import SimilaritySlices.Slices
import SimilarityDimension.General

/-! Dimension drop without exact collisions gives an almost-sure family of full invariant slices. -/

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

theorem drop_slices {X : Set E} (hc : IsCompact X) (hn : X.Nonempty)
    (h : ∀ a, Set.MapsTo (D.letter a) X X)
    (hf : D.Full) {s : ℝ} (hp : ∀ a, D.μ.p a = D.r a ^ s)
    (ho : ∀ n, Function.Injective (D.F (n:=n)))
    (hx : dimH X < min (ENNReal.ofReal s) (finrank ℝ E)) :
    ∃ V : Submodule ℝ E, V ≠ ⊥ ∧ V ≠ ⊤ ∧ D.preserves V ∧
      ∀ᵐ x ∂D.measure, x ∈ X ∧ dimH {z ∈ X | z - x ∈ V} = finrank ℝ V := by
  have he := D.supported hc.isClosed hn h
  have hm : D.measure X ≠ 0 := by
    have hh : D.measure Set.univ ≤ D.measure X := by
      refine measure_mono_ae ?_
      filter_upwards [he] with x hx' _ using hx'
    rw [measure_univ] at hh
    exact (zero_lt_one.trans_le hh).ne'
  have hl := ((D.coding_dimension hf).2.2.1 X hm).trans_lt hx
  obtain ⟨V,hv,hd⟩ := (D.invariant_minimum hf).1
  refine ⟨V,?_,?_,(D.stable_iff V).mp hv, he.and (D.full_slices V hv hc he hd)⟩
  · intro h0
    have hk : finrank ℝ V = 0 := by simp [h0]
    rw [D.natural_free hp ho V hv h0,hk,Nat.cast_zero,zero_add] at hd
    exact (ne_of_lt (hl.trans_le (min_le_left _ _))) (congrArg ENNReal.ofReal hd)
  · intro h0
    have hk : finrank ℝ V = finrank ℝ E := by rw [h0,finrank_top]
    have hle : (finrank ℝ E : ℝ) ≤ D.dim := by
      rw [hd,hk]
      exact le_add_of_nonneg_right ((D.down V hv).dim_nn.trans (D.down V hv).dim_exact)
    have ht := ENNReal.ofReal_le_ofReal hle
    rw [ENNReal.ofReal_natCast] at ht
    exact (hl.trans_le (min_le_right _ _)).not_ge ht


end SIFS

end SimilarityDimension
