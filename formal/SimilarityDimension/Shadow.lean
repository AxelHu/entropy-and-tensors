import SimilarityDimension.Grid

/-! Orthogonal representatives of quotients and changes of direction. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Module Submodule
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
   (V W : Submodule ℝ E)

def shadow : E →L[ℝ] E := Vᗮ.starProjection

lemma shadow_bound (x : E) : ‖shadow V x‖ ≤ ‖x‖ :=
  Vᗮ.norm_starProjection_apply_le _

lemma split_shadow (x : E) : V.starProjection x + shadow V x = x :=
  starProjection_add_starProjection_orthogonal _

lemma drop_shadow (x : E) : x - shadow V x = V.starProjection x :=
  sub_eq_iff_eq_add'.mpr (add_comm _ _ |>.trans (split_shadow V x) |>.symm)

lemma zero_shadow {x : E} : shadow V x = 0 ↔ x ∈ V := by
  change Vᗮ.starProjection x = 0 ↔ _
  rw [starProjection_orthogonal_val,sub_eq_zero,eq_comm,starProjection_eq_self_iff]

lemma shadow_eq {x y : E} : shadow V x = shadow V y ↔ x-y ∈ V := by
  rw [←zero_shadow,map_sub,sub_eq_zero]

lemma shadow_smaller {V W : Submodule ℝ E} (h : V ≤ W) (x : E) :
    shadow W (shadow V x) = shadow W x := by
  symm
  rw [shadow_eq,drop_shadow]
  exact h (V.starProjection_apply_mem x)

lemma shadow_mono {V W : Submodule ℝ E} (h : V ≤ W) (x : E) :
    ‖shadow W x‖ ≤ ‖shadow V x‖ := by
  simpa only [shadow_smaller h] using shadow_bound W (shadow V x)

@[simp] lemma shadow_bot (x : E) : shadow ⊥ x = x := by simp [shadow, starProjection_top]
@[simp] lemma shadow_top (x : E) : shadow ⊤ x = 0 := (zero_shadow _).mpr trivial

variable (U : E ≃ₗᵢ[ℝ] E)
omit [FiniteDimensional ℝ E] in
def turn := V.comap U.toLinearEquiv.toLinearMap

omit [FiniteDimensional ℝ E] in
@[simp] lemma turn_mem {x : E} : x ∈ turn V U ↔ U x ∈ V := Iff.rfl

omit [FiniteDimensional ℝ E] in
lemma turn_dim : finrank ℝ (turn V U) = finrank ℝ V := by
  rw [turn,comap_equiv_eq_map_symm]
  exact (U.toLinearEquiv.symm.submoduleMap V).finrank_eq.symm

lemma turn_shadow (x : E) : shadow V (U x) = U (shadow (turn V U) x) := by
  have ha : V.starProjection (U x) = U ((turn V U).starProjection x) := by
    apply eq_starProjection_of_mem_orthogonal
    · exact (turn V U).starProjection_apply_mem _
    rw [←map_sub, mem_orthogonal]
    intro y hy
    rw [←U.apply_symm_apply y, U.inner_map_map]
    apply (mem_orthogonal _ _).mp (sub_starProjection_mem_orthogonal _)
    simpa using hy
  simp only [shadow,starProjection_orthogonal_val,ha,map_sub]

omit [FiniteDimensional ℝ E] in
lemma turn_one : turn V 1 = V := by ext; exact Iff.rfl

omit [FiniteDimensional ℝ E] in
lemma turn_mul (G : E ≃ₗᵢ[ℝ] E) : turn V (U*G) = turn (turn V U) G := by ext; exact Iff.rfl

end SimilarityDimension
