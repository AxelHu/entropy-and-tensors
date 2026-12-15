import SimilarityDimension.CommutatorCost

/-! Linearized commutator motion after replacing both factors by net points. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module Filter Topology Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {K : Subgroup (Spin E)} {X Y : Op E} {t : ℝ}

variable {H : Subgroup (Spin E)} {r : ℝ}

open scoped commutatorElement
variable {δ C : ℝ} {u v g h : Spin E}

def firstConst (C : ℝ) := C^2+C
def secondConst (C : ℝ) :=
  2*(firstConst C+1) + 2*C^2 + 2*C*firstConst C

lemma firstConst_nn (hC : 0 ≤ C) : 0 ≤ firstConst C := by unfold firstConst; positivity
lemma secondConst_nn (hC : 0 ≤ C) : 0 ≤ secondConst C := by
  have := firstConst_nn hC
  unfold secondConst
  positivity

omit [FiniteDimensional ℝ E] in
lemma single_twist (ht : 0 ≤ t) (he : t ≤ δ) (hδ : δ ≤ 1)
    (hx : ‖X‖ ≤ C) (hg : ‖depart g‖ ≤ r)
    (hh : ‖depart h - t • X‖ ≤ (t*‖X‖)^2)
    (hu : dist u g ≤ δ) (hv : dist v h ≤ δ) :
    ‖depart ⁅u,v⁆ - t • (twirl g X-X)‖ ≤ 2*r*δ + secondConst C * δ^2 := by
  have hC := (norm_nonneg _).trans hx
  have hδ' := ht.trans he
  have hp : t*‖X‖ ≤ δ*C := mul_le_mul he hx (norm_nonneg _) hδ'
  have he' := hh.trans (pow_le_pow_left₀ (by positivity) hp 2)
  have hb : ‖depart h‖ ≤ δ*firstConst C := by
    refine (retract h t X ht).trans ?_
    unfold firstConst
    linarith only [he',hp,mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hδ' hδ) (sq_nonneg C)]
  have hb' : ‖depart v‖ ≤ δ*(firstConst C+1) := by
    have hd : ‖depart v - depart h‖ ≤ δ := by rw [depart_sub,←spin_dist];exact hv
    linarith only [norm_le_norm_sub_add (depart v) (depart h),hd,hb]
  have h1 : dist ⁅u,v⁆ ⁅g,v⁆ ≤ 2*(δ*(firstConst C+1))*δ :=
    (twist_cost _ _ _).trans (mul_le_mul (by linarith only [hb']) hu dist_nonneg
      (by have := firstConst_nn hC;positivity))
  have h2 : dist ⁅g,v⁆ ⁅g,h⁆ ≤ 2*r*δ :=
    (twist_cost' _ _ _).trans (mul_le_mul (by linarith only [hg]) hv dist_nonneg
      (by have := (norm_nonneg _).trans hg; positivity))
  have hd := (dist_triangle ⁅u,v⁆ ⁅g,v⁆ ⁅g,h⁆).trans (add_le_add h1 h2)
  rw [spin_dist,←depart_sub] at hd
  rw [smul_sub,←map_smul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (depart ⁅g,h⁆) _).trans
    (add_le_add hd ((twist_expand _ _ _).trans (c:=2*(δ*C)^2 + 2*(δ*C)*(δ*firstConst C)) ?_) |>.trans ?_)
  · rw [norm_smul,Real.norm_of_nonneg ht]
    exact add_le_add (mul_le_mul_of_nonneg_left he' (by norm_num))
      (mul_le_mul (by linarith only [hp]) hb (norm_nonneg _) (by positivity))
  · unfold secondConst
    exact le_of_eq (by ring)

end SimilarityDimension
