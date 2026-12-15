import SimilarityDimension.SmallCover
import SimilarityDimension.Ripple

/-! From mean squares to uniform estimates without a spectral representation. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module Filter Topology Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {K : Subgroup (Spin E)} {X Y : Op E} {t : ℝ}

variable {H : Subgroup (Spin E)} {r : ℝ}

open MeasureTheory Real
variable {u v : Spin E} {f g : Spin E → ℝ} {B δ L : ℝ}


lemma point_from_cover (hf : StepLip L f) (hL : 0 ≤ L)
    (T : Finset (Spin E)) (hT : ∀ x, ∃ z ∈ T, dist x z ≤ δ) (u : Spin E) :
    (f u)^2 ≤ 2*(T.card*energy f+(L*δ)^2) := by
  have hi := hf.cont
  let G (x : Spin E) := ∑ z ∈ T, (f (z*x))^2
  have hc : Continuous G := continuous_finset_sum _ fun _ _ => by fun_prop
  have hp (x : Spin E) : (f u)^2 ≤ 2*(G x+(L*δ)^2) := by
    obtain ⟨z,hz,hd⟩ := hT (u*x⁻¹)
    rw [←spin_dist_right x,mul_assoc,inv_mul_cancel,mul_one] at hd
    have h := (hf u (z*x)).trans (mul_le_mul_of_nonneg_left hd hL)
    have he := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
    have hh : (f (z*x))^2 ≤ G x := single_le_sum (f:=fun y => (f (y*x))^2)
      (fun _ _ => sq_nonneg _) hz
    linarith only [he,hh,sq_nonneg (f u-2*f (z*x))]
  have h := integral_mono (integrable_const (μ:=area E) ((f u)^2))
    (haar_integrable (by fun_prop : Continuous (fun x => 2*(G x+(L*δ)^2)))) hp
  have hg : (∫ x, G x ∂area E) = T.card*energy f := by
    unfold G
    rw [integral_finset_sum _ (fun i _ => haar_integrable (by fun_prop))]
    simp_rw [show ∀ z, (∫ x, (f (z*x))^2 ∂area E) = energy f from energy_shift f]
    rw [sum_const,nsmul_eq_mul]
  rw [integral_const_mul,integral_add (haar_integrable hc) (integrable_const _),hg] at h
  simpa using h

theorem energy_point (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ q : ℝ, 0 ≤ q ∧ ∀ r t : ℝ, 0 < r → 1 ≤ t →
      ∀ L : ℝ, 0 ≤ L → ∀ f : Spin E → ℝ, StepLip L f → ∀ u : Spin E,
        (f u)^2 ≤ 2*(exp (q*(r+1)*t)*energy f + (2*L*exp (-(r*t)))^2) := by
  obtain ⟨q,hq⟩ := spin_cover (E:=E)
  refine ⟨q,by positivity,fun r t hr ht L hL f hf u => ?_⟩
  let n := ⌈r*t⌉₊
  have ht' : 0 ≤ t := by linarith
  obtain ⟨T,hT,hh⟩ := hq n
  refine (point_from_cover hf hL T hh u).trans
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_right ?_ (energy_nn f))
      (pow_le_pow_left₀ (by positivity) ?_ 2)) (by positivity))
  · refine (Nat.cast_le.mpr hT).trans ?_
    rw [Nat.cast_pow]
    refine (pow_le_pow_left₀ (by positivity)
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp q)) n).trans ?_
    rw [←exp_nat_mul,exp_le_exp]
    have h : (n:ℝ) ≤ (r+1)*t := by
      linarith only [ht,Nat.ceil_lt_add_one (by positivity : 0 ≤ r*t)]
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) q)]
  · rw [←mul_assoc,mul_comm L]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (Nat.le_ceil _))) (by positivity)

end SimilarityDimension
