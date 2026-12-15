import SteinerMatching.Forces
import SteinerMatching.Table

/-! Pairwise work and the angular cost of odd splits. -/
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace SteinerMatching
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 1400000

local notation "k" => (Fintype.card ι : ℝ)

def angularGap (u : ι → E) (i j : ι) := 1-⟪u i,u j⟫

lemma angularGap_pos {u : ι → E} (hu : ∀ i, ‖u i‖ ≤ 1) (i j : ι) :
    0 ≤ angularGap u i j := by
  apply sub_nonneg.mpr
  exact (real_inner_le_norm _ _).trans
    ((mul_le_mul (hu i) (hu j) (norm_nonneg _) zero_le_one).trans (by simp))

lemma angularGap_symm (u : ι → E) (i j : ι) : angularGap u i j = angularGap u j i := by
  unfold angularGap; rw [real_inner_comm]

lemma angularGap_work (x u : ι → E) (hu : ∀ i, ‖u i‖ ≤ 1) (i j : ι) :
    ⟪u i-u j,x i-x j⟫^2 ≤ dist (x i) (x j)*(2*dist (x i) (x j)*angularGap u i j) := by
  have h := abs_real_inner_le_norm (u i-u j) (x i-x j)
  have ht := sq_le_sq.mpr (h.trans (le_abs_self _))
  rw [mul_pow,norm_sub_sq_real] at ht
  have h' : ‖u i‖^2+‖u j‖^2 ≤ 2 := by
    nlinarith [hu i,hu j,norm_nonneg (u i),norm_nonneg (u j)]
  rw [dist_eq_norm,angularGap]
  linarith only [ht,mul_le_mul_of_nonneg_right h' (sq_nonneg ‖x i-x j‖)]

variable [Fintype ι]
lemma all_work (x u : ι → E) (hs : ∑ i, u i = 0) (hx : ∀ i, ⟪u i,x i⟫=‖x i‖) :
    (∑ i, ∑ j, ⟪u i-u j,x i-x j⟫) = 2*k*∑ i, ‖x i‖ := by
  have h0 (i : ι) : (∑ j, ⟪u j,x i⟫) = 0 := by rw [← sum_inner,hs,inner_zero_left]
  have h1 : (∑ i, ∑ j, ⟪u i,x j⟫) = 0 := by rw [sum_comm];simp [h0]
  simp only [inner_sub_left,inner_sub_right,hx,sum_sub_distrib,h0,h1,sum_const,card_univ,
    nsmul_eq_mul,← mul_sum]
  ring

lemma work_bound (x u : ι → E) (hs : ∑ i, u i = 0) (hx : ∀ i, ⟪u i,x i⟫=‖x i‖)
    (hu : ∀ i, ‖u i‖ ≤ 1) (d : ι → ι → ℝ) (hd : ∀ i j, d i j = dist (x i) (x j)) :
    (k*∑ i, ‖x i‖)^2 ≤ 2*total d*total (fun i j => d i j*angularGap u i j) := by
  have h := cauchy (univ (α:=ι) ×ˢ univ (α:=ι)) (fun ij => d ij.1 ij.2)
    (fun ij => 2*d ij.1 ij.2*angularGap u ij.1 ij.2) (fun ij => ⟪u ij.1-u ij.2,x ij.1-x ij.2⟫)
    (by intros;dsimp only;rw [hd];exact dist_nonneg)
    (by intro ij _;dsimp only;rw [hd];exact mul_nonneg (by positivity) (angularGap_pos hu _ _))
    (by intro ij _;dsimp only;rw [hd];exact angularGap_work _ _ hu _ _)
  simp only [sum_product,all_work x u hs hx,mul_assoc,← mul_sum] at h
  unfold total
  linarith only [h]

variable [DecidableEq ι]

lemma split_angularGap {u : ι → E} (hs : ∑ i, u i = 0) (s : Finset ι) :
    (s.card:ℝ)*sᶜ.card ≤ cross s (angularGap u) := by
  have h : ∑ j ∈ sᶜ, u j = -(∑ i ∈ s, u i) := by
    rw [← sum_add_sum_compl s] at hs
    exact eq_neg_of_add_eq_zero_right hs
  simp only [cross,angularGap,sum_sub_distrib,sum_const,nsmul_eq_mul,← inner_sum,h,← sum_inner,
    inner_neg_right,sum_neg_distrib,real_inner_self_eq_norm_sq,mul_one]
  linarith only [sq_nonneg ‖∑ i ∈ s, u i‖]

omit [DecidableEq ι] in
lemma ang_sum {u : ι → E} (hs : ∑ i, u i = 0) {r : ι → ℝ} (hr : ∑ i, r i=1) :
    total (fun i j => (r i+r j)*angularGap u i j) = k := by
  have he : (∑ i, ∑ j, r i*angularGap u i j) = k := by
    simp only [← mul_sum,angularGap,sum_sub_distrib,← inner_sum,hs,inner_zero_right,sub_zero,
      sum_const,nsmul_eq_mul,card_univ,mul_one,← sum_mul,hr,one_mul]
  have he' : (∑ i, ∑ j, r j*angularGap u i j) = k := by
    rw [sum_comm]
    simpa only [angularGap_symm u] using he
  simp only [total,add_mul,sum_add_distrib,he,he'];ring

lemma Table.angular (a : Table ι) {u : ι → E} (hs : ∑ i, u i = 0)
    (hu : ∀ i, ‖u i‖ ≤ 1) :
    total (fun i j => a.x i j *angularGap u i j) ≤ k-tri k*a.Z := by
  have h := total_mono (f:=fun i j => a.x i j*angularGap u i j)
    (g:=fun i j => (a.r i+a.r j)*angularGap u i j-price a.z i j*angularGap u i j)
    (by intro i j;dsimp only;rw [← sub_mul];exact mul_le_mul_of_nonneg_right (a.edge _ _).top (angularGap_pos hu _ _))
  rw [total_sub,ang_sum hs a.norm,total_price _ (angularGap_symm u)] at h
  refine h.trans (sub_le_sub_left (sum_priced a.nonneg ?_) _)
  intro s hz
  exact (cross_card s (a.sides s hz).1 (a.sides s hz).2).trans (split_angularGap hs s)

end SteinerMatching
