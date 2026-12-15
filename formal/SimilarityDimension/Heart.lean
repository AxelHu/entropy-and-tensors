import SimilarityDimension.CentralLift
import SimilarityDimension.CentralTrace
import SimilarityDimension.Patches

/-! A normal open subgroup whose closed derived group has centerless tangent algebra. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module Filter Topology Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {K : Subgroup (Spin E)} {X Y : Op E} {t : ℝ}



/-- A centerless tangent algebra is sufficient for the geometric refinement. -/
def Heart (H : Subgroup (Spin E)) : Prop :=
  ∀ X : Op E, Jet H X → Central H X → X = 0

structure Hub (K : Subgroup (Spin E)) where
  closed : IsClosed (K : Set (Spin E))
  r : ℝ
  pos : 0 < r
  lock : ∀ g ∈ K, ‖depart g‖ ≤ r → ∀ Y : Op E, Central K Y → twirl g Y = Y

lemma hub_exists (hc : IsClosed (K : Set (Spin E))) : Nonempty (Hub K) := by
  obtain ⟨r,hr,he⟩ := local_central hc
  exact ⟨⟨hc,r,hr,he⟩⟩

namespace Hub
variable (U : Hub K)

def H := derived (patch K U.r)

omit [FiniteDimensional ℝ E] in
lemma h_closed : IsClosed (U.H : Set (Spin E)) := derived_closed _

omit [FiniteDimensional ℝ E] in
lemma h_le : U.H ≤ K :=
  (derived_le (patch_closed U.closed U.pos)).trans (patch_le _ _)

omit [FiniteDimensional ℝ E] in
lemma h_normal : InvariantUnder K U.H := ((self_invariant K).patch U.r).derived

omit [FiniteDimensional ℝ E] in
lemma central_on_patch (hy : Central K Y) : ∀ g ∈ patch K U.r, twirl g Y = Y := by
  have hi : patch K U.r ≤ stillGroup Y :=
    (Subgroup.closure_le _).mpr fun g hg => U.lock g hg.1 hg.2 Y hy
  exact fun _ hg => hi hg

theorem heart : Heart U.H := by
  intro X hx hh
  have hc := central_lift U.h_closed U.h_normal hx hh
  exact derived_central_zero (patch_closed U.closed U.pos) hx (U.central_on_patch hc)

end Hub

end SimilarityDimension
