import VertexPairs.Rows
import VertexPairs.Bounds

/-! Each site of the cloud is far from the cloud on average; the two types are checked
separately. -/
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace VertexPairs
variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq I]
  {v : I → E} {z : ℝ}
set_option maxHeartbeats 1400000

lemma savings {n : ℝ} (hn : 3 ≤ n) :
    n * a n⁻¹ + 2 * b n⁻¹ ≤ 1 - 7 / 600 := by
  have hp : 0 < n := by linarith
  unfold a b
  field_simp
  linarith

variable [Fintype I]
local notation "nI" => (Fintype.card I : ℝ)

lemma Gram.vertex (h : Gram v nI⁻¹) (hn : 3 ≤ nI) (c : I) :
    (∑ i, (1 - dist (v c) (point v i))) < 40*nI*(1-1/6000) := by
  have hp : 0 < nI := by linarith
  have ha : nI⁻¹ ≤ 1/3 := by rw [inv_eq_one_div];gcongr
  have hb := edges_bound (f:=fun i j => 1-dist (v c) (w v i j))
    (g:=fun i j => a nI⁻¹ + b nI⁻¹*(hit c i + hit c j))
    (fun _ _ ne => (h.vw_bounds (inv_pos.mpr hp) ha c ne).2)
  rw [edges_vw] at hb
  rw [point_row v (fun x => 1 - dist (v c) x)]
  simp_rw [h.vv,sum_hit]
  linarith [mul_le_mul_of_nonneg_left (savings hn) (show 0 ≤ nI-1 by linarith)]

lemma Gram.edge (h : Gram v nI⁻¹) (hn : 3 ≤ nI) {c e : I} (ne : c ≠ e) :
    (∑ i, (1 - dist (w v c e) (point v i))) < 40*nI*(1-1/6000) := by
  have hp : 0 < nI := by linarith
  have ha : nI⁻¹ ≤ 1/3 := by rw [inv_eq_one_div];gcongr
  have hsum : (∑ i, (1-dist (w v c e) (v i))) ≤ 1 - 7 / 600 := by
    refine le_trans (sum_le_sum (s:=univ) (g:=fun i => a nI⁻¹ + b nI⁻¹*(hit i c + hit i e))
      (fun i _ => ?_)) ?_
    · rw [dist_comm]
      exact (h.vw_bounds (inv_pos.mpr hp) ha i ne).2
    simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,sum_hit']
    linarith [savings hn]
  have hb := edges_bound (f:=fun i j => 1-dist (w v c e) (w v i j))
    (g:=fun i j => 3/10*(hit c i+hit c j+hit e i+hit e j) +
      4/10*(hit c i*hit e j + hit c j*hit e i))
    (fun _ _ nx => (h.ww_bounds ne nx).2)
  rw [edges_ww _ _ ne] at hb
  rw [point_row v (fun x => 1 - dist (w v c e) x)]
  linarith [mul_le_mul_of_nonneg_left hsum (show 0 ≤ 39*nI+1 by positivity)]

lemma Gram.row (h : Gram v nI⁻¹) (hn : 3 ≤ nI) (c : Sites I) :
    (∑ i, (1 - dist (point v i) (point v c))) < 40*nI*(1-1/6000) := by
  simp_rw [dist_comm _ (point v c)]
  conv_lhs =>
    arg 2;ext i;arg 2;arg 1;unfold point
  by_cases hc : c.2.2=0 ∧ c.1 ≠ c.2.1
  · simp_rw [if_pos hc];exact h.edge hn hc.2
  simp_rw [if_neg hc];exact h.vertex hn c.1

lemma Gram.diameter (h : Gram v nI⁻¹) (hn : 3 ≤ nI) (x y : Sites I) :
    dist (point v x) (point v y) ≤ 1 := by
  have hp : 0 < nI := by linarith
  have ha : nI⁻¹ ≤ 1/3 := by rw [inv_eq_one_div];gcongr
  unfold point
  split
  · rename_i hx
    split
    · exact (h.ww_bounds hx.2 (by tauto)).1
    rw [dist_comm]
    exact (h.vw_bounds (inv_pos.mpr hp) ha _ hx.2).1
  split
  · exact (h.vw_bounds (inv_pos.mpr hp) ha _ (by tauto)).1
  have hv : 0 ≤ hit x.1 y.1 := by unfold hit;split <;> norm_num
  linarith [h.vv x.1 y.1]

end VertexPairs
