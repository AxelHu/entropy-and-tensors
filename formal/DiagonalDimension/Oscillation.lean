import DiagonalDimension.Wave
import DiagonalDimension.Spread

/-! A finite Fourier decay estimate for the sum of independent increments. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {Ω Γ K X Y Z : Type*} [Fintype Ω] [Fintype Γ]

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
lemma wave_total (g : J → ℝ) : wave (∑ j, g j) = ∏ j, wave (g j) := by
  simp only [wave,Complex.ofReal_sum,sum_mul,Complex.exp_sum]

variable (ν : J → Law Γ) (Y : J → Γ → ℝ)

lemma osc_tally :
    osc (joint ν) (tally Y univ) = ∏ j, osc (ν j) (Y j) := by
  simp only [osc,tally,wave_total,joint,Complex.ofReal_prod,Fintype.prod_sum,prod_mul_distrib]

lemma osc_sample (h : ∀ j x y, 0 < (ν j).p x → 0 < (ν j).p y → |Y j x - Y j y| ≤ 1) :
    ‖osc (joint ν) (tally Y univ)‖ ≤ Real.exp (-(1/8)*spread (joint ν) (tally Y univ)) := by
  rw [osc_tally,norm_prod,spread_tally,mul_sum,Real.exp_sum]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => osc_small (ν i) (Y i) (h i))

lemma osc_tensor (R : ℝ) (h : ∀ j, ‖osc (ν j) (Y j)‖ ≤ Real.exp (-R * spread (ν j) (Y j))) :
    ‖osc (joint ν) (tally Y univ)‖ ≤ Real.exp (-R * spread (joint ν) (tally Y univ)) := by
  rw [osc_tally,norm_prod,spread_tally,mul_sum,Real.exp_sum]
  exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => h i)

end DiagonalDimension
