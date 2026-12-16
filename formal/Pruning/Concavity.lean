import Pruning.Lottery

/-! Power inequalities controlling the number of retained children and the second moments. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

theorem tangent {a x : ℝ} (ha : 0 < a) (hu : a < 1) (hx : 0 ≤ x) :
    x^a + a*(1-x) ≤ 1 := by
  have h := Real.geom_mean_le_arith_mean2_weighted ha.le
    (sub_nonneg.mpr hu.le) hx (show 0 ≤ (1:ℝ) by norm_num) (by ring)
  rw [Real.one_rpow,mul_one] at h
  linarith

theorem mass_power {a x : ℝ} (hx : 0 ≤ x) :
    x^(1-a) * x^a = x := by
  rw [← Real.rpow_add' hx (by linarith : 1-a+a ≠ 0),show 1-a+a = 1 by ring,Real.rpow_one]

theorem budget {I : Type} [Fintype I] {a : ℝ} (ha : 0 < a) (hu : a < 1)
    {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i ≤ 1) :
    ∑ i, (p i)^(1-a) ≤ (Fintype.card I : ℝ)^a := by
  let n : ℝ := Fintype.card I
  rcases (show 0 ≤ n by unfold n; positivity).eq_or_lt with h|hn
  · have hz : Fintype.card I = 0 := by unfold n at h; exact_mod_cast h.symm
    haveI := Fintype.card_eq_zero_iff.mp hz
    simp [Real.zero_rpow ha.ne']
  have h (i : I) : (p i)^(1-a) * n^(1-a) ≤ (1-a)*(p i * n)+a := by
    rw [← Real.mul_rpow (hp i) hn.le]
    have h1 := tangent (sub_pos.mpr hu) (by linarith : 1-a < 1) (mul_nonneg (hp i) hn.le)
    linarith
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hn (1-a))
  change _ ≤ n^a * n^(1-a)
  rw [mul_comm (n^a),mass_power hn.le,sum_mul]
  refine (sum_le_sum (s:=univ) (fun i _ => h i)).trans ?_
  rw [sum_add_distrib,← mul_sum,← sum_mul,sum_const,nsmul_eq_mul,card_univ]
  change (1-a)*((∑ i, p i)*n)+n*a ≤ n
  nlinarith [mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hn.le hs)
    (sub_nonneg.mpr hu.le)]

theorem absorb {a z x : ℝ} (ha : 0 < a) (hu : a < 1)
    (hx : 0 ≤ x) (hl : x ≤ z) (hz : z ≤ 1) :
    x^a + a * (z-x) ≤ z^a := by
  rcases (hx.trans hl).eq_or_lt with h0 | h
  · have hh := hl.antisymm (h0 ▸ hx)
    rw [hh,sub_self,mul_zero,add_zero]
  have he := mul_le_mul_of_nonneg_right
    (tangent ha hu (div_nonneg hx h.le : 0 ≤ x/z)) (Real.rpow_nonneg h.le a)
  rw [add_mul,Real.div_rpow hx h.le,div_mul_cancel₀ _ (Real.rpow_pos_of_pos h a).ne',
      one_mul] at he
  refine le_trans (add_le_add le_rfl ?_) he
  have hle : z ≤ z^a := by
    simpa using Real.rpow_le_rpow_of_exponent_ge h hz hu.le
  have hpos := sub_nonneg.mpr ((div_le_one h).mpr hl)
  rw [show a*(z-x) = a*(1-x/z)*z by field_simp]
  exact mul_le_mul_of_nonneg_left hle (mul_nonneg ha.le hpos)

theorem absorb2 {a z x : ℝ} (ha : 0 < a) (hu : a < 1)
    (hx : 0 ≤ x) (hl : x ≤ z) (hz : z ≤ 1) :
    x^(1+a) + a * (x * (z-x)) ≤ x*z^a := by
  rw [Real.rpow_add' hx (by linarith : 1+a ≠ 0),Real.rpow_one]
  nlinarith [mul_le_mul_of_nonneg_left (absorb ha hu hx hl hz) hx]

end Pruning
