import RealOverlap.Flux

/-! A discriminant form of Cauchy--Schwarz for the two expected profiles. -/
noncomputable section
namespace RealOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open MeasureTheory
variable {A B : Type*} [Fintype A] [Fintype B]
  (μ : Law A) (ν : Law B) (X : A → ℝ) (Y : B → ℝ)

lemma totalFlux_i (b : Bool) : Integrable (totalFlux μ ν X Y b) :=
  integrable_finset_sum _ fun z _ => flux_i μ ν X Y b z

private lemma integrated_quadratic (b : Bool) (r : ℝ) :
    0 ≤ (9 * dispersion μ X) * (r * r) +
        (-(∫ u, totalFlux μ ν X Y b u)) * r + 9 * dispersion ν Y := by
  have h := integral_mono ((totalFlux_i μ ν X Y b).mul_const r)
    ((((tail_i μ X b).const_mul (r*r)).add (tail_i ν Y b)).const_mul (18 : ℝ))
    (fun u => flux_quadratic μ ν X Y b u r)
  simp only [Pi.add_apply, integral_mul_const, integral_const_mul] at h
  rw [integral_add
    ((tail_i μ X b).const_mul (r*r)) (tail_i ν Y b), integral_const_mul] at h
  rw [← tail_area μ X b, ← tail_area ν Y b]
  linarith

theorem totalFlux_bound (b : Bool) :
    (∫ u, totalFlux μ ν X Y b u) ≤ 18 * √(dispersion μ X * dispersion ν Y) := by
  have h := discrim_le_zero (integrated_quadratic μ ν X Y b)
  unfold discrim at h
  apply (div_le_iff₀' (by norm_num : (0 : ℝ) < 18)).mp
  apply Real.le_sqrt_of_sq_le
  nlinarith

end RealOverlap
