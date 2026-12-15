import CriticalSlices.BranchMass
import CriticalSlices.OuterNull

/-! A common probability has the two required mass exponents. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

namespace Tower
open Metric MeasureTheory
variable {D : SIFS A E} {d b : ℝ} (s : Tower D ⊥ d) {V : Space E}
    [∀ i, MeasurableSpace (s.alph i)] [∀ i, MeasurableSingletonClass (s.alph i)]

lemma projected_thin (hv : D.Stable V) (hc : ∀ i, (s.p i).Slim V b)
    (a : ℝ) (ha : 0 < a) (hd : a < d-b) :
    Thin (stream s.alph) (fun x => shadow V (s.code x)) a := by
  exact projection_thin s.alph s.time s.size _ (s.branches hv hc) a ha hd

end Tower
end FixedSlices
