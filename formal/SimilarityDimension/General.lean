import SimilarityDimension.Dimensions
import SimilarityDimension.ActiveRead

/-! Exact dimension formula for arbitrary finite similarity systems spanning their ambient space. -/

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

/-- No hypothesis on the compact rotation group, separation, field of definition,
or absence of exact relations. -/
theorem invariant_minimum (hf : D.Full) : IsLeast D.Scores D.dim :=
  D.minimum hf fun W hw hf' hs => (D.down W hw).strict_general hs hf'

open MeasureTheory
variable [MeasurableSpace E] [BorelSpace E]

/-- The minimum, local dimension and exact Hausdorff dimension coincide for
every probability measure satisfying the self-similarity identity. -/
theorem similarity_dimension (hf : D.Full)
    {ν : Measure E} [IsProbabilityMeasure ν]
    (hν : ν = Measure.sum (fun a => ENNReal.ofReal (D.μ.p a) • ν.map (D.letter a))) :
    D.Formula ν := D.formula_of_minimum (D.invariant_minimum hf) hν

theorem coding_dimension (hf : D.Full) : D.Formula D.measure :=
  D.similarity_dimension hf D.fixed_point

end SIFS

end SimilarityDimension
