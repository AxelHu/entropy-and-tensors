import VertexPairs.Distances

/-! Ordered-edge multiplicities and incidence counts. -/
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace VertexPairs
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq I]
  {v : I → E} {z : ℝ}
set_option maxHeartbeats 1400000

abbrev Sites (I : Type*) := I × I × Fin 40
def point (v : I → E) (p : Sites I) : E :=
  if p.2.2 = 0 ∧ p.1 ≠ p.2.1 then w v p.1 p.2.1 else v p.1

variable [Fintype I]

def edges (f : I → I → ℝ) : ℝ :=
  ∑ i, ∑ j, if i = j then 0 else f i j

lemma edges_bound {f g : I → I → ℝ} (h : ∀ i j, i ≠ j → f i j ≤ g i j) :
    edges f ≤ edges g := by
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by split <;> simp_all

lemma edges_sum (f : I → I → ℝ) :
    edges f = (∑ i, ∑ j, f i j) - ∑ i, f i i := by
  unfold edges
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  have a : ∀ j, (if i = j then 0 else f i j) =
      f i j - (if i = j then f i j else 0) := by intro j;split <;> simp
  simp_rw [a]
  simp [sum_sub_distrib]

lemma point_row (v : I → E) (f : E → ℝ) :
    (∑ i, f (point v i)) = (39 * Fintype.card I + 1 : ℝ) * (∑ i, f (v i)) +
      edges (fun i j => f (w v i j)) := by
  have aux (i j : I) : (∑ k : Fin 40, f (point v (i,j,k))) =
      39*f (v i) + (if i = j then f (v i) else 0) + if i = j then 0 else f (w v i j) := by
    have hh (k : Fin 40) : f (point v (i,j,k)) =
        f (v i) + (if k = 0 then if i = j then 0 else f (w v i j)-f (v i) else 0) := by
      by_cases h : i=j <;> by_cases e : k=0 <;> simp [point,h,e]
    simp_rw [hh]
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      sum_ite_eq',if_pos (mem_univ _)]
    split <;> ring
  simp only [Sites, Fintype.sum_prod_type,aux,sum_add_distrib]
  unfold edges
  simp only [sum_const,card_univ,nsmul_eq_mul,sum_ite_eq,mem_univ,if_true,← mul_sum]
  ring

lemma sum_hit (c : I) : (∑ i, hit c i) = 1 := by simp [hit]
lemma sum_hit' (c : I) : (∑ i, hit i c) = 1 := by simp [hit]

lemma edges_vw (α β : ℝ) (c : I) :
    edges (fun i j => α + β * (hit c i + hit c j)) =
      ((Fintype.card I:ℝ)-1) * ((Fintype.card I:ℝ) * α + 2*β) := by
  rw [edges_sum]
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_hit]
  ring

lemma edges_ww (k l : I) (ne : k≠l) :
    edges (fun i j => 3/10*(hit k i+hit k j+hit l i+hit l j) +
      4/10*(hit k i*hit l j + hit k j*hit l i)) =
        3/10*(4*((Fintype.card I:ℝ)-1))+4/10*2 := by
  rw [edges_sum]
  have aux (i : I) : hit k i * hit l i = 0 := by
    by_cases hi : k=i
    · subst k; simp [hit,Ne.symm ne]
    simp [hit,hi]
  simp only [aux,mul_zero,add_zero,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,
    ← mul_sum,← sum_mul,sum_hit]
  ring

end VertexPairs
