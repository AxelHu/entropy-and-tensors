import PlanarStar.Vectors

/-! Normalize by the comparison cost, keep coincident labels, and
maximize over a compact set. -/
open Real Finset Metric
open scoped RealInnerProductSpace
noncomputable section
namespace PlanarStar
set_option maxHeartbeats 850000
variable {ι : Type} [Fintype ι]

def total (m : ι → ℝ) (v : ι → Plane) := ∑ i, m i*‖v i‖
def row (m : ι → ℝ) (v : ι → Plane) (j : ι) := ∑ i, m i*‖v i-v j‖

lemma total_scale (m : ι → ℝ) (v : ι → Plane) {s : ℝ} (hs : 0 ≤ s) :
    total m (s • v) = s*total m v := by
  simp only [total,Pi.smul_apply,norm_smul,Real.norm_of_nonneg hs,mul_sum,mul_left_comm]

lemma row_scale (m : ι → ℝ) (v : ι → Plane) (j : ι) {s : ℝ} (hs : 0 ≤ s) :
    row m (s • v) j = s*row m v j := by
  simp only [row,Pi.smul_apply,← smul_sub,norm_smul,Real.norm_of_nonneg hs,mul_sum,mul_left_comm]

lemma row_add {m : ι → ℝ} (hm : ∀ i, 0 ≤ m i) (x y : ι → Plane) (j : ι) :
    row m (x+y) j ≤ row m x j+row m y j := by
  simp only [row,Pi.add_apply,← sum_add_distrib]
  apply sum_le_sum; intro i _
  rw [←mul_add,add_sub_add_comm]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (hm i)

lemma total_compact {m : ι → ℝ} (hm : ∀ i,0 < m i) :
    IsCompact {x | total m x ≤ 1} := by
  have hc : Continuous (total m) := by unfold total;fun_prop
  refine (isCompact_univ_pi (fun i => isCompact_closedBall (0:Plane) (1/m i))).of_isClosed_subset
    (isClosed_le hc continuous_const) ?_
  intro x h i _
  rw [mem_closedBall,dist_zero_right,le_div_iff₀ (hm i),mul_comm]
  exact (single_le_sum (f:=fun j => m j*‖x j‖)
    (fun j _ => mul_nonneg (hm j).le (norm_nonneg _)) (mem_univ i)).trans h

structure Extremal (m : ι → ℝ) (x : ι → Plane) (c : ℝ) : Prop where
  positive : ∀ i, 0 < m i
  small : total m x ≤ 1
  large : ∀ j, c ≤ row m x j
  best : ∀ y, ∃ j, row m y j ≤ c*total m y
  excess : L < c

lemma Extremal.nz {m : ι → ℝ} {x : ι → Plane} {c : ℝ} (he : Extremal m x c)
    (j : ι) : x j ≠ 0 := by
  intro h
  have e := he.large j
  simp only [row,h,sub_zero] at e
  exact (not_lt.mpr (e.trans he.small)) (by linarith [he.excess,show 1 < L by norm_num [L]])

lemma find_max [Nonempty ι] (m : ι → ℝ) (hm : ∀ i,0 < m i)
    {k : ℝ} (hk : L < k) (v : ι → Plane) (hv : ∀ i,k*total m v < row m v i) :
    ∃ (x : ι → Plane) (c : ℝ), Extremal m x c ∧ k<c := by
  let s : Set (ι → Plane) := {x | total m x ≤ 1}
  let H : (univ : Finset ι).Nonempty := univ_nonempty
  let F := fun x => univ.inf' H (row m x)
  have hc : Continuous F := by
    have he : F = univ.inf' H (fun j x => row m x j) :=
      funext fun x => (Finset.inf'_apply H (fun j y => row m y j) x).symm
    rw [he]; exact Continuous.finset_inf' H fun _ _ => by unfold row;fun_prop
  have hn : s.Nonempty := ⟨0,by simp [s,total]⟩
  obtain ⟨x,hx,ht⟩ := (total_compact hm).exists_isMaxOn hn hc.continuousOn
  have best (y : ι → Plane) : ∃ j, row m y j ≤ F x*total m y := by
    have hp : 0 ≤ total m y := sum_nonneg fun i _ => mul_nonneg (hm i).le (norm_nonneg _)
    rcases eq_or_lt_of_le hp with h|h
    · have hy (i : ι) : y i = 0 := by
        have he : m i*‖y i‖ ≤ total m y := single_le_sum (f:=fun j => m j*‖y j‖)
          (fun j _ => mul_nonneg (hm j).le (norm_nonneg _)) (mem_univ i)
        by_contra ne
        exact (mul_pos (hm i) (norm_pos_iff.mpr ne)).not_ge (he.trans h.ge)
      exact ⟨Classical.arbitrary ι,by simp [row,hy,← h]⟩
    have hs : (total m y)⁻¹ • y ∈ s := by
      show total m _ ≤ 1
      rw [total_scale _ _ (inv_nonneg.mpr h.le),inv_mul_cancel₀ h.ne']
    have hq : F ((total m y)⁻¹ • y) ≤ F x := ht hs
    obtain ⟨j,_,hj⟩ := exists_mem_eq_inf' H (row m ((total m y)⁻¹ • y))
    unfold F at hq
    rw [hj,row_scale _ _ _ (inv_nonneg.mpr h.le),← div_eq_inv_mul,div_le_iff₀ h] at hq
    exact ⟨j,hq⟩
  obtain ⟨j,hj⟩ := best v
  have hv' : 0 ≤ total m v := sum_nonneg fun i _ => mul_nonneg (hm i).le (norm_nonneg _)
  have hF : k < F x := lt_of_mul_lt_mul_right ((hv j).trans_le hj) hv'
  exact ⟨x,F x,⟨hm,hx,fun j => inf'_le _ (mem_univ j),best,hk.trans hF⟩,hF⟩

end PlanarStar
