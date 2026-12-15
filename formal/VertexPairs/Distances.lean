import VertexPairs.Simplex

/-! Three distance laws for lifted simplex edges. -/
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace VertexPairs
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq I]
  {v : I → E} {z : ℝ}
set_option maxHeartbeats 1400000

def Gram (v : I → E) (z : ℝ) := ∀ i j, ⟪v i,v j⟫ = (hit i j - z)/2

def w (v : I → E) (i j : I) : E := t • (v i + v j)

lemma Gram.vv (h : Gram v z) (i j : I) :
    1 - dist (v i) (v j) = hit i j := by
  by_cases e : i=j
  · simp [e]
  have q : dist (v i) (v j)^2 = 1 := by
    rw [dist_eq_norm,norm_sub_sq_real,← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq,h i i,h j j,h i j,hit_self,hit_self,
      show hit i j = 0 from if_neg e]
    ring
  rw [show hit i j = 0 from if_neg e]
  nlinarith [dist_nonneg (x:=v i) (y:=v j)]

lemma Gram.vw (h : Gram v z) (k : I) {i j : I} (ne : i≠j) :
    dist (v k) (w v i j)^2 = 1 -(3/2-2*t)*z -t*(hit k i + hit k j) := by
  rw [dist_eq_norm,norm_sub_sq_real,← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  unfold w
  simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left,
    inner_add_right,h _ _,hit_self,show hit i j = 0 from if_neg ne,
    show hit j i = 0 from if_neg (Ne.symm ne)]
  linear_combination (1-2*z)*t_sq

lemma Gram.ww (h : Gram v z) {i j k l : I} (e : i≠j) (f : k≠l) :
    dist (w v i j) (w v k l)^2 = 1 -(hit i k+hit i l+hit j k+hit j l)/2 := by
  rw [dist_eq_norm,norm_sub_sq_real,← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  unfold w
  simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left,
    inner_add_right,h _ _,hit_self,show hit i j = 0 from if_neg e,
    show hit j i = 0 from if_neg (Ne.symm e),show hit k l = 0 from if_neg f,
    show hit l k = 0 from if_neg (Ne.symm f)]
  linear_combination (2-hit i k-hit i l-hit j k-hit j l)*t_sq

end VertexPairs
