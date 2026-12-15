import DiagonalDimension.Aperture
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Finite Fourier sums and a characteristic-function bound from paired samples. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {Ω Γ K X Y Z : Type*} [Fintype Ω] [Fintype Γ]

open scoped ComplexConjugate

def wave (x : ℝ) := Complex.exp (x * Complex.I)

lemma wave_add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  simp only [wave,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma wave_sub (x y : ℝ) : wave (x-y) = wave x * conj (wave y) := by
  rw [wave,wave,wave,Complex.ofReal_sub,sub_mul,←Complex.exp_conj,map_mul,Complex.conj_ofReal,
    Complex.conj_I,mul_neg,←Complex.exp_add,sub_eq_add_neg]

lemma wave_re (x : ℝ) : (wave x).re = Real.cos x := Complex.exp_ofReal_mul_I_re x
lemma wave_unit (x : ℝ) : ‖wave x‖ = 1 := Complex.norm_exp_ofReal_mul_I x

lemma wave_sum (w f : Ω → ℝ) :
    ‖∑ x, (w x:ℂ)*wave (f x)‖ ^ 2 =
      ∑ x, ∑ y, w x * w y * Real.cos (f x - f y) := by
  rw [Complex.sq_norm,←Complex.ofReal_re (Complex.normSq _),←Complex.mul_conj]
  rw [map_sum,sum_mul,Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum,Complex.re_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [map_mul,Complex.conj_ofReal,show (w x:ℂ)*wave (f x)*((w y:ℂ)*conj (wave (f y))) =
    ((w x*w y:ℝ):ℂ)*wave (f x - f y) by rw [Complex.ofReal_mul,wave_sub];ring]
  simp [Complex.mul_re,wave_re]

def osc (μ : Law Ω) (f : Ω → ℝ) := ∑ x, (μ.p x:ℂ)*wave (f x)

lemma mean_cos_le (μ : Law Ω) (f : Ω → ℝ) (b : ℝ) :
    mean μ (fun x => Real.cos (f x + b)) ≤ ‖osc μ f‖ := by
  have he : (osc μ f * wave b).re = mean μ (fun x => Real.cos (f x+b)) := by
    simp only [osc,sum_mul,mul_assoc,←wave_add,Complex.re_sum,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,wave_re,zero_mul,sub_zero,mean]
  rw [←he]
  exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul,wave_unit,mul_one])

lemma cos_quad {x : ℝ} (h : |x| ≤ 1) : Real.cos x ≤ 1 - (1/4)*x^2 := by
  have hs : |x|^4 ≤ |x|^2 := pow_le_pow_of_le_one (abs_nonneg _) h (by norm_num)
  have hc := le_of_abs_le (Real.cos_bound h)
  rw [sq_abs] at hs
  linarith [sq_nonneg x]

theorem osc_small (μ : Law Ω) (f : Ω → ℝ) (h : ∀ x y, 0 < μ.p x → 0 < μ.p y → |f x - f y| ≤ 1) :
    ‖osc μ f‖ ≤ Real.exp (-(1/8)*spread μ f) := by
  have he : ‖osc μ f‖^2 =
      mean (indep μ μ) (fun p => Real.cos (f p.1 - f p.2)) := by
    rw [osc,wave_sum,mean]
    simp only [Fintype.sum_prod_type,indep]
  have ht := mean_le (indep μ μ) (fun p hp => cos_quad (h p.1 p.2
    ((maps_fst μ μ).positive hp) ((maps_snd μ μ).positive hp)))
  rw [←he,mean_sub,mean_const,mean_left] at ht
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  rw [←Real.exp_nat_mul]
  push_cast
  refine ht.trans (le_trans ?_ (Real.add_one_le_exp _))
  unfold spread
  linarith

end DiagonalDimension
