import SteinerMatching.Sharp

/-! Distance rows of a centered multiset, with multiplicities. -/
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace SteinerMatching
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
set_option maxHeartbeats 1600000
local notation "k" => (Fintype.card ι : ℝ)
local notation "d" => (finrank ℝ E : ℝ)

omit [InnerProductSpace ℝ E] in
lemma count_others (x : ι → E) {L : ℝ} (h : ∀ i j, x i≠x j → dist (x i) (x j)=L) (i) :
    (∑ j, dist (x i) (x j)^2)=(k-Nat.card {j // x j=x i})*L^2 := by
  classical
  have hd (j) : dist (x i) (x j)^2 = L^2-(if x j=x i then L^2 else 0) := by
    by_cases he : x j=x i
    · simp [he]
    simp [he,h i j (Ne.symm he)]
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp only [hd,sum_sub_distrib,← sum_filter,sum_const,card_univ,nsmul_eq_mul,sub_mul]

lemma row_sum (x : ι → E) (hs : ∑ i, x i = 0) (i) :
    (∑ j,dist (x i) (x j)^2)=k*‖x i‖^2+∑ j,‖x j‖^2 := by
  simp only [dist_eq_norm,norm_sub_sq_real,sum_sub_distrib,sum_add_distrib,
    ← mul_sum,← inner_sum,hs,inner_zero_right,sum_const,nsmul_eq_mul,card_univ]
  ring

lemma row_factor {D r u : ℝ} (hd : 0 ≤ D) (hr : 0 < r) :
    (k-u)*(2*r)^2=k*(factor D*r)^2+k*(factor D*r)^2 ↔ u*(D+1)=k := by
  rw [mul_pow (factor D),factor_sq hd]
  have hp : 0 < D+1 := by positivity
  rw [← sub_eq_zero]
  conv_rhs => rw [← sub_eq_zero]
  have h : (k-u)*(2*r)^2 - (k*(2*D/(D+1)*r^2)+k*(2*D/(D+1)*r^2))=
      (-(4*r^2)/(D+1))*(u*(D+1)-k) := by
    field_simp;ring
  rw [h,mul_eq_zero,or_iff_right (by exact div_ne_zero (neg_ne_zero.mpr (by positivity)) hp.ne')]

lemma balanced (x : ι → E) {D r : ℝ} (hd : 0 ≤ D) (hr : 0 < r)
    (h : ∀ i j, x i≠x j → dist (x i) (x j)=2*r)
    (hs : ∑ i, x i=0) (hn : ∀ i, ‖x i‖=factor D*r) (i) :
    (Nat.card {j // x j=x i} : ℝ)*(D+1)=k := by
  rw [← row_factor (ι:=ι) hd hr,← count_others x h,row_sum x hs]
  simp [hn]

lemma balanced_back [Nonempty ι] (x : ι → E) {D r : ℝ} (hd : 0 < D) (hr : 0 < r)
    (h : ∀ i j, x i≠x j → dist (x i) (x j)=2*r)
    (hs : ∑ i, x i=0) (hm : ∀ i, (Nat.card {j // x j=x i} : ℝ)*(D+1)=k)
    (i) : ‖x i‖=factor D*r := by
  have hk : 0 < k := by exact_mod_cast Fintype.card_pos
  have he (j) := (row_factor (ι:=ι) hd.le hr).mpr (hm j)
  simp_rw [← count_others x h,row_sum x hs] at he
  have hu (j) : ‖x j‖^2=‖x i‖^2 := mul_left_cancel₀ hk.ne' (by linarith only [he j,he i])
  have hh := he i
  rw [sum_congr rfl (fun j _ => hu j),sum_const,card_univ,nsmul_eq_mul] at hh
  have hv : ‖x i‖^2=(factor D*r)^2 :=
    mul_left_cancel₀ hk.ne' (by linarith only [hh])
  nlinarith [norm_nonneg (x i),mul_pos (factor_pos hd) hr]

end SteinerMatching
