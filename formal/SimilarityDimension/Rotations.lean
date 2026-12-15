import SimilarityDimension.Probes

/-! Euclidean rotations with the bi-invariant operator metric (including dimension zero). -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module Filter Topology Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev Spin (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  E ≃ₗᵢ[ℝ] E
abbrev Op (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E

lemma mat_inj : Function.Injective (mat (E:=E)) := by
  intro x y h
  ext z
  exact congrArg (fun a : Op E => a z) h

@[simp] lemma mat_one : mat (1 : Spin E) = 1 := rfl
@[simp] lemma mat_mul (u v : Spin E) : mat (u*v) = mat u * mat v := rfl
@[simp] lemma mat_apply (u : Spin E) (v : E) : mat u v = u v := rfl

lemma mat_le (g : Spin E) : ‖mat g‖ ≤ 1 :=
  (mat g).opNorm_le_bound zero_le_one fun x => by simp

@[simp] lemma op_mul_mat (x : Op E) (u : Spin E) : ‖x*mat u‖ = ‖x‖ :=
  x.opNorm_comp_linearIsometryEquiv u

@[simp] lemma mat_mul_op (u : Spin E) (x : Op E) : ‖mat u*x‖ = ‖x‖ := by
  have h (g : Spin E) (y : Op E) : ‖mat g*y‖ ≤ ‖y‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (mat_le g))
  refine (h _ _).antisymm ?_
  simpa only [←mul_assoc,←mat_mul,inv_mul_cancel,mat_one,one_mul] using h u⁻¹ (mat u*x)

scoped instance spinMetric : MetricSpace (Spin E) := MetricSpace.induced mat mat_inj inferInstance

lemma spin_dist (g u : Spin E) : dist g u = ‖mat g - mat u‖ := dist_eq_norm (mat g) (mat u)

lemma mat_isometry : Isometry (mat (E:=E)) := by intro x y; rfl

@[fun_prop] lemma mat_cont : Continuous (mat (E:=E)) := mat_isometry.continuous

@[simp] lemma spin_dist_left (g x y : Spin E) : dist (g*x) (g*y) = dist x y := by
  rw [spin_dist,spin_dist,mat_mul,mat_mul,←mul_sub,mat_mul_op]

@[simp] lemma spin_dist_right (g x y : Spin E) : dist (x*g) (y*g) = dist x y := by
  rw [spin_dist,spin_dist,mat_mul,mat_mul,←sub_mul,op_mul_mat]

@[simp] lemma spin_dist_inv (x y : Spin E) : dist x⁻¹ y⁻¹ = dist x y := by
  rw [←spin_dist_left x,←spin_dist_right y]
  simp [dist_comm]

scoped instance spinTopGroup : IsTopologicalGroup (Spin E) where
  continuous_mul := mat_isometry.isEmbedding.continuous_iff.mpr
    ((mat_cont.comp continuous_fst).mul (mat_cont.comp continuous_snd))
  continuous_inv := (Isometry.of_dist_eq fun x y => spin_dist_inv x y).continuous

end SimilarityDimension
