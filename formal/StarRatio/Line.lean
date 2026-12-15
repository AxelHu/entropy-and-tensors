import StarRatio.Radial
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The uniform interval model, used as a comparator in all dimensions. -/
open MeasureTheory
noncomputable section
namespace StarRatio
open Filter Topology Finset

set_option maxHeartbeats 900000


def line (f : ℝ → ℝ) (q : ℝ) :=
  (∫ x in (-1:ℝ)..1, f (q*x))/2

lemma line_mon (n : ℕ) (q : ℝ) :
    line (fun t => t^n) q = q^n*line (fun t => t^n) 1 := by
  simp only [line,mul_pow,intervalIntegral.integral_const_mul,one_pow]; ring

lemma line_zero (q : ℝ) : line (fun _ => 0) q=0 := by simp [line]

lemma line_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (q : ℝ) :
    line (fun t => f t+g t) q=line f q+line g q := by
  unfold line
  rw [intervalIntegral.integral_add
    (show IntervalIntegrable (fun t => f (q*t)) volume (-1) 1 from
      Continuous.intervalIntegrable (by fun_prop) _ _)
    (show IntervalIntegrable (fun t => g (q*t)) volume (-1) 1 from
      Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

lemma line_scale (c : ℝ) (f : ℝ → ℝ) (q : ℝ) :
    line (fun t => c*f t) q=c*line f q := by
  simp only [line,intervalIntegral.integral_const_mul];ring

lemma line_odd (n : ℕ) : line (fun t => t^(2*n+1)) 1=0 := by
  have he : (-1:ℝ)^(2*n+1+1)=1 := Even.neg_one_pow ⟨n+1,by omega⟩
  simp [line,integral_pow,he]

lemma line_even (n : ℕ) : ((2:ℝ)*n+1)*line (fun t => t^(2*n)) 1 = 1 := by
  have he : (-1:ℝ)^(2*n+1) = -1 := Odd.neg_one_pow ⟨n,rfl⟩
  simp only [line,one_mul,integral_pow,he,one_pow]
  push_cast
  field_simp;ring

lemma sqrt_plus_one {x : ℝ} (hx : 0 ≤ x) :
    x^((1:ℝ)/2+1) = Real.sqrt x*x := by
  rcases hx.eq_or_lt with h|h
  · rw [← h,Real.zero_rpow (by norm_num),mul_zero]
  rw [Real.rpow_add h,Real.rpow_one,Real.sqrt_eq_rpow]

lemma line_formula {q : ℝ} (hq : 0 < q) (hb : q ≤ 1) :
    1-line saving q =
      (Real.sqrt (1+q)*(1+q)-Real.sqrt (1-q)*(1-q))/(3*q) := by
  have h : IntervalIntegrable (fun t => Real.sqrt (1-q*t)) volume (-1) 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  unfold line saving
  rw [intervalIntegral.integral_sub intervalIntegrable_const h,
    intervalIntegral.integral_const,
    intervalIntegral.integral_comp_mul_left (fun t => Real.sqrt (1-t)) hq.ne',
    intervalIntegral.integral_comp_sub_left Real.sqrt 1]
  simp only [smul_eq_mul,mul_neg,mul_one,sub_neg_eq_add,Real.sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (by norm_num : (-1:ℝ)<1/2)),
    sqrt_plus_one (by positivity : 0≤1+q),sqrt_plus_one (sub_nonneg.mpr hb)]
  simp only [Real.sqrt_eq_rpow]
  field_simp;ring

lemma line_bound {q : ℝ} (hq : 0 < q) (hb : q ≤ 1) :
    amp q*(1-line saving q) ≤ 4/3 := by
  have hs := sub_nonneg.mpr hb
  have hn : 0 ≤ 1+q := by positivity
  have hm : 1-q ≤ Real.sqrt (1+q)*Real.sqrt (1-q) := by
    rw [← Real.sqrt_mul hn,Real.le_sqrt hs (mul_nonneg hn hs)]
    nlinarith
  rw [line_formula hq hb,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  unfold amp
  nlinarith [mul_le_mul_of_nonneg_right hm hs,congrArg (fun t => t*(1+q)) (Real.sq_sqrt hn)]

lemma line_chord : amp 1*(1-line saving 1)=4/3 := by
  rw [line_formula (by norm_num : (0:ℝ)<1) le_rfl]
  unfold amp
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤1+1)
  norm_num only [sub_self,mul_one,mul_zero,sub_zero] at h ⊢
  nlinarith

end StarRatio
