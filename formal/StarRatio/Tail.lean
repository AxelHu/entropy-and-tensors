import StarRatio.Cone
import Mathlib.Analysis.SpecificLimits.Normed

/-! A four-scale linear functional detecting high even degrees. -/
noncomputable section
namespace StarRatio
open Filter Topology Finset

set_option maxHeartbeats 900000


def probe (q : ℝ) (f : ℝ → ℝ) :=
  7/4 * (f 1+f (-1)-f q-f (-q)) - (f 1+f (-1)-f (q^2)-f (-(q^2)))

lemma probe_odd (q : ℝ) (n : ℕ) : probe q (fun t => t^(2*n+1))=0 := by
  have ho : Odd (2*n+1) := ⟨n,rfl⟩
  simp [probe,ho.neg_pow]

lemma probe_even (q : ℝ) (n : ℕ) :
    probe q (fun t => t^(2*n)) = 2*(1-q^(2*n))*(3/4-q^(2*n)) := by
  have ho : Even (2*n) := ⟨n,by omega⟩
  simp only [probe,ho.neg_pow,one_pow,pow_right_comm q 2 (2*n)]
  ring

lemma probe_small {q : ℝ} (hq : 0 ≤ q) (hb : q ≤ 1) {n : ℕ}
    (hn : (2:ℝ)*n*(1-q) ≤ 1/4) : probe q (fun t => t^(2*n)) ≤ 0 := by
  rw [probe_even]
  have h := one_add_mul_le_pow (by linarith : -2 ≤ q-1) (2*n)
  rw [add_sub_cancel] at h
  push_cast at h
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (by norm_num) (sub_nonneg.mpr (pow_le_one₀ hq hb))) (by linarith)

lemma probe_bound {q : ℝ} (hq : 0 ≤ q) (hb : q ≤ 1) (n : ℕ) :
    probe q (fun t => t^(2*n)) ≤ 4 := by
  rw [probe_even]
  have ht := pow_le_one₀ hq hb (n:=2*n)
  nlinarith [pow_nonneg hq (2*n)]

lemma probe_limit {q : ℝ} (hq : 0 ≤ q) (hb : q ≤ 1) :
    Tendsto (fun n => probe q (trunc n)) atTop (𝓝 (probe q saving)) := by
  have a := trunc_limit (by norm_num : |(1:ℝ)|≤1)
  have b := trunc_limit (by norm_num : |(-1:ℝ)|≤1)
  have c : |q|≤1 := by rwa [abs_of_nonneg hq]
  have d : |q^2|≤1 := by rw [abs_of_nonneg (sq_nonneg _)];exact pow_le_one₀ hq hb
  exact (((((a.add b).sub (trunc_limit c)).sub
    (trunc_limit (by rwa [abs_neg] : |-q| ≤ 1)))).const_mul (7/4)).sub
     (((a.add b).sub (trunc_limit d)).sub (trunc_limit (by rwa [abs_neg] : |-(q^2)| ≤ 1)))

lemma probe_saving {e : ℝ} (he : 0 < e) (hb : e ≤ 1/16) :
    e/8 ≤ probe (1-e^2) saving := by
  have ht : 1 ≤ Real.sqrt 2 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have h1 : Real.sqrt 2-e^2 ≤ Real.sqrt (1- -(1-e^2)) := by
    rw [Real.le_sqrt (by nlinarith) (by nlinarith)]
    have hh : e^2 ≤ 1 := by nlinarith
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),
      mul_le_mul_of_nonneg_right ht (sq_nonneg e),mul_le_mul_of_nonneg_right hh (sq_nonneg e)]
  have h2 : Real.sqrt (1-(1-e^2)^2) ≤ 3*e/2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (e^2)]⟩
  have h3 : Real.sqrt (1- -((1-e^2)^2)) ≤ Real.sqrt 2 := by
    apply Real.sqrt_le_sqrt
    have hx : e^2 ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg e)]
  simp only [probe,saving,sub_sub_cancel,sub_self,Real.sqrt_zero,Real.sqrt_sq he.le,
    show (1:ℝ)- -1 = 2 by norm_num]
  nlinarith

end StarRatio
