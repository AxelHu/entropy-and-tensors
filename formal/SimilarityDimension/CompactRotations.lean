import SimilarityDimension.Rotations

/-! Compactness of the rotation group, via the closed unit ball in operator space. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module Filter Topology Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]

theorem spin_image :
    Set.range (mat (E:=E)) = {x : Op E | ∀ z, ‖x z‖ = ‖z‖} := by
  ext x
  constructor
  · rintro ⟨g,rfl⟩
    exact g.norm_map
  intro hx
  let y : E →ₗᵢ[ℝ] E := ⟨x.toLinearMap,hx⟩
  exact ⟨LinearIsometryEquiv.ofSurjective y
    ((LinearMap.injective_iff_surjective (f:=y.toLinearMap)).mp y.injective),rfl⟩

scoped instance spinCompact : CompactSpace (Spin E) where
  isCompact_univ := by
    rw [mat_isometry.isEmbedding.isCompact_iff,Set.image_univ]
    apply (isCompact_closedBall (0:Op E) 1).of_isClosed_subset
    · rw [spin_image]
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun z => isClosed_eq (by fun_prop) continuous_const
    rintro _ ⟨u,rfl⟩
    rw [mem_closedBall,dist_zero_right]
    exact mat_le _

end SimilarityDimension
