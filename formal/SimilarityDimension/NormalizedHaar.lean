import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Convex.Integral

/-! Probability Haar measure on compact groups; both invariances, without choices of scale. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open MeasureTheory Measure
open Module Filter Topology Metric
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]

def uniformHaar (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] : Measure G := haarMeasure ⊤

instance haarProbability : IsProbabilityMeasure (uniformHaar G) where
  measure_univ := haarMeasure_self (K₀:=⊤)

instance haarLaw : IsHaarMeasure (uniformHaar G) := isHaarMeasure_haarMeasure _

instance haarRight [T2Space G] [SecondCountableTopology G] :
    IsMulRightInvariant (uniformHaar G) := by
  refine ⟨fun g => ?_⟩
  symm
  apply (haarMeasure_eq_iff ⊤ _).mpr
  change (uniformHaar G).map (· * g) Set.univ = 1
  rw [Measure.map_apply (by fun_prop) MeasurableSet.univ,Set.preimage_univ,measure_univ]

lemma haar_integrable {F : Type*} [NormedAddCommGroup F] {f : G → F}
    (hf : Continuous f) : Integrable f (uniformHaar G) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end SimilarityDimension
