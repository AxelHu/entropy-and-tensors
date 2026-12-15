import DiagonalDimension.Hausdorff
import DiagonalDimension.Nonhomogeneous

/-! The formula in terms of the least dimension of a full-measure Borel set. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

open Metric MeasureTheory Filter Topology
open scoped ENNReal

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I] [LinearOrder I]

/-- Every positive-mass subset has at least the computed dimension and a Borel
set of full measure has exactly that dimension. -/
theorem hausdorff_dimension (sep : D.Separate) (hm : Monotone D.chi) :
    (∀ T : Set (I → ℝ), D.selfAffine T ≠ 0 → ENNReal.ofReal D.dim ≤ dimH T) ∧
    ∃ T : Set (I → ℝ), MeasurableSet T ∧ D.selfAffine Tᶜ = 0 ∧ dimH T = ENNReal.ofReal D.dim :=
  hausdorff_of_local D.selfAffine (D.local_law sep hm D.coupling)

theorem nonhomogeneous_hausdorff (hm : StrictMono D.chi) (ho : D.NoOverlap) :
    IsLeast {u : ℝ≥0∞ | ∃ T : Set (I → ℝ), MeasurableSet T ∧ D.selfAffine Tᶜ = 0 ∧ u = dimH T}
      (ENNReal.ofReal (min (Fintype.card I:ℝ) D.conventional)) := by
  rw [←D.capped,←D.free_dim (D.separate_of_strict hm) ho]
  obtain ⟨hl,T,hT,h₁,h₂⟩ := D.hausdorff_dimension (D.separate_of_strict hm) hm.monotone
  refine ⟨⟨T,hT,h₁,h₂.symm⟩,?_⟩
  rintro _ ⟨S,_,hs,rfl⟩
  refine hl S fun h => ?_
  have he := measure_union_null h hs
  simp at he

end DIFS

end DiagonalDimension
