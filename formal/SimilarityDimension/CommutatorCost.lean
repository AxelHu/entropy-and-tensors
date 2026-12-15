import SimilarityDimension.Derived

/-! Small commutators improve net errors by a selectable constant factor. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module Filter Topology Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped commutatorElement

lemma twirl_change (g h : Spin E) (X : Op E) :
    ‖twirl g X-twirl h X‖ ≤ 2*‖X‖*dist g h := by
  rw [twirl_apply,twirl_apply]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (mat h * X * mat g⁻¹) _).trans ?_
  rw [←sub_mul,←sub_mul,op_mul_mat,←mul_sub]
  refine (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq ?_
  rw [mat_mul_op,←spin_dist,←spin_dist,spin_dist_inv]
  ring

lemma twist_cost (g h u : Spin E) :
    dist ⁅g,u⁆ ⁅h,u⁆ ≤ 2*‖depart u‖*dist g h := by
  rw [commutatorElement_def,commutatorElement_def,spin_dist_right,spin_dist,
    ←depart_sub,←twirl_depart,←twirl_depart]
  exact twirl_change _ _ _

lemma twist_cost' (g h u : Spin E) :
    dist ⁅u,g⁆ ⁅u,h⁆ ≤ 2*‖depart u‖*dist g h := by
  rw [←spin_dist_inv,show ⁅u,g⁆⁻¹ = ⁅g,u⁆ by rw [commutatorElement_def,commutatorElement_def];group,
    show ⁅u,h⁆⁻¹ = ⁅h,u⁆ by rw [commutatorElement_def,commutatorElement_def];group]
  exact twist_cost _ _ _

lemma twist_expand (g h : Spin E) (X : Op E) :
    ‖depart ⁅g,h⁆ - (twirl g X-X)‖ ≤
      2*‖depart h-X‖ + 2*‖X‖*‖depart h‖ := by
  have hi : ‖twirl g X-X‖ ≤ 2*‖X‖ :=
    (norm_sub_le _ _).trans_eq (by rw [LinearIsometry.norm_map,two_mul])
  have he : depart ⁅g,h⁆ * mat h = twirl g (depart h)-depart h := by
    rw [commutatorElement_def,twirl_depart,depart_sub,depart,mat_mul,sub_mul,one_mul,
      mul_assoc,invmat_mat,mul_one]
  rw [←op_mul_mat _ h,sub_mul,he]
  have hh : twirl g (depart h)-depart h-(twirl g X-X)*mat h =
      twirl g (depart h-X)-(depart h-X) - (twirl g X-X)*depart h := by
    rw [map_sub,depart,mul_sub,mul_one]
    abel
  rw [hh]
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans_eq (by rw [LinearIsometry.norm_map,two_mul]))
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))))

end SimilarityDimension
