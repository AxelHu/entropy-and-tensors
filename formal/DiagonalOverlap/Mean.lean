import PadicOverlap.Sample

/-! Finite real expectations and independent products. -/
noncomputable section
namespace DiagonalOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

variable {Ω Γ J : Type*} [Fintype Ω] [Fintype Γ]

def mean (μ : Law Ω) (f : Ω → ℝ) : ℝ := ∑ w, μ.p w * f w

theorem mean_mono (μ : Law Ω) {f g : Ω → ℝ} (h : ∀ w, f w ≤ g w) :
    mean μ f ≤ mean μ g :=
  sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (μ.nn w)

lemma mean_nn (μ : Law Ω) {f : Ω → ℝ} (h : ∀ w, 0 ≤ f w) : 0 ≤ mean μ f :=
  sum_nonneg fun w _ => mul_nonneg (μ.nn w) (h w)

@[simp] lemma mean_const (μ : Law Ω) (x : ℝ) : mean μ (fun _ => x) = x := by
  simp [mean, ← sum_mul, total]

lemma mean_sum (μ : Law Ω) (s : Finset J) (f : Ω → J → ℝ) :
    mean μ (fun w => ∑ j ∈ s, f w j) = ∑ j ∈ s, mean μ fun w => f w j := by
  simp only [mean, mul_sum]
  rw [sum_comm]

lemma mean_add (μ : Law Ω) (f g : Ω → ℝ) :
    mean μ (fun w => f w + g w) = mean μ f + mean μ g := by
  simp [mean, mul_add, sum_add_distrib]

lemma mean_left (μ : Law Ω) (x : ℝ) (f : Ω → ℝ) :
    mean μ (fun w => x * f w) = x * mean μ f := by
  rw [mean, mean, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma mean_right (μ : Law Ω) (x : ℝ) (f : Ω → ℝ) :
    mean μ (fun w => f w * x) = mean μ f * x := by
  simp [mean, sum_mul, mul_assoc]

def indep (μ : Law Ω) (ν : Law Γ) : Law (Ω × Γ) where
  p z := μ.p z.1 * ν.p z.2
  nn z := mul_nonneg (μ.nn _) (ν.nn _)
  total := by simp [Fintype.sum_prod_type, ← mul_sum, total]

lemma mean_indep (μ : Law Ω) (ν : Law Γ) (f : Ω → Γ → ℝ) :
    mean (indep μ ν) (fun z => f z.1 z.2) =
      mean μ (fun w => mean ν (f w)) := by
  simp [mean, indep, Fintype.sum_prod_type, mul_sum, mul_assoc]

lemma mean_factor (μ : Law Ω) (ν : Law Γ) (f : Ω → ℝ) (g : Γ → ℝ) :
    mean (indep μ ν) (fun z => f z.1 * g z.2) = mean μ f * mean ν g := by
  rw [mean_indep μ ν (fun w a => f w * g a)]
  simp_rw [mean_left, mean_right]

end DiagonalOverlap
