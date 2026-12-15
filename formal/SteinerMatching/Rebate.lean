import SteinerMatching.Covariance

/-! A three-vector centroid saving for pairs in a priced triple. -/
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace SteinerMatching
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 1400000

lemma three_numbers {r s t d : ℝ} (ht : 0 < t) (hr : t ≤ r) (hs : t ≤ s)
    (hh : |r-s|+2*t ≤ d) :
    4/3*(r*(t^2/s) + s*(t^2/r) + t^2) ≤ d^2-(r-s)^2 := by
  have h₁ : r*(t^2/s)+s*(t^2/r) ≤ 2*t^2+t*|r-s| := by
    have ho := ht.trans_le hr
    have hp := ht.trans_le hs
    field_simp
    rcases le_total r s with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ r*s-t*(s-r) by
        linarith only [mul_le_mul_of_nonneg_right hr hp.le,mul_nonneg ht.le ho.le])]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith only [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ r*s-t*(r-s) by
        linarith only [mul_le_mul_of_nonneg_right hs ho.le,mul_nonneg ht.le hp.le])]
  have h₂ := pow_le_pow_left₀ (by positivity) hh 2
  linarith only [h₁,h₂,sq_abs (r-s),mul_nonneg ht.le (abs_nonneg (r-s))]

lemma variance_formula (s : Finset ι) (x : ι → E) :
    ∑ i ∈ s, ∑ j ∈ s, ‖x i-x j‖^2 =
      2*s.card*(∑ i ∈ s, ‖x i‖^2)-2*‖∑ i ∈ s, x i‖^2 := by
  simp only [norm_sub_sq_real,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    ← mul_sum,← inner_sum,← sum_inner,real_inner_self_eq_norm_sq]
  ring

lemma triple_saving (s : Finset ι) (hs : s.card=3) (x : ι → E) (t : ℝ) (ht : 0 < t)
    (hp : ∀ i ∈ s, t ≤ ‖x i‖)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i≠j → |‖x i‖-‖x j‖|+2*t ≤ ‖x i-x j‖) :
    ‖∑ i ∈ s, x i‖ + 2/3*(∑ i ∈ s, t^2/‖x i‖) ≤ ∑ i ∈ s, ‖x i‖ := by
  classical
  have hpair (i : ι) (hi : i ∈ s) (j : ι) (hj : j ∈ s) :
      4/3*(‖x i‖*(t^2/‖x j‖)+‖x j‖*(t^2/‖x i‖)+t^2)-(if j=i then 4*t^2 else 0) ≤
      ‖x i-x j‖^2-‖‖x i‖-‖x j‖‖^2 := by
    by_cases he : i=j
    · subst j
      have ho := ht.trans_le (hp i hi)
      rw [if_pos rfl,mul_div_cancel₀ _ ho.ne',sub_self,sub_self,norm_zero,norm_zero]
      linarith
    rw [if_neg (Ne.symm he),sub_zero, Real.norm_eq_abs,sq_abs]
    exact three_numbers ht (hp _ hi) (hp _ hj) (hd _ hi _ hj he)
  have hc := sum_le_sum (s:=s) fun i hi => sum_le_sum (s:=s) fun j hj => hpair i hi j hj
  have hdiag (i) (hi : i ∈ s) : (∑ j ∈ s, if j=i then 4*t^2 else 0) = 4*t^2 := by
    simp [hi]
  simp only [sum_sub_distrib] at hc
  rw [sum_congr rfl hdiag,variance_formula s x,variance_formula s (fun i => ‖x i‖)] at hc
  simp only [Real.norm_eq_abs,abs_norm,sq_abs, ← mul_sum,sum_add_distrib,
    sum_const,nsmul_eq_mul,hs,Nat.cast_ofNat,← sum_mul] at hc
  have hv : 0 < ∑ i ∈ s, ‖x i‖ :=
    sum_pos (fun i hi => ht.trans_le (hp _ hi)) (card_pos.mp (by omega))
  apply le_of_mul_le_mul_left _ hv
  linarith only [hc,sq_nonneg ((∑ i ∈ s, ‖x i‖)-‖∑ i ∈ s, x i‖)]

end SteinerMatching
