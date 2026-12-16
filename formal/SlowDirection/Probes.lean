import SlowDirection.Escape
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Two stable guard readings with a score independent of the suffix translation. -/
noncomputable section
namespace SlowDirection
open Finset
open scoped Classical

lemma probe_pair (u v a b : ℝ) :
    (u-v)^2*(a^2+b^2) ≤ (2+u^2+v^2)*((a+u*b)^2+(a+v*b)^2) := by
  have h₁ : (u-v)^2*b^2 ≤ 2*((a+u*b)^2+(a+v*b)^2) := by
    nlinarith only [sq_nonneg (2*a+u*b+v*b)]
  have h₂ : (u-v)^2*a^2 ≤ (u^2+v^2)*((a+u*b)^2+(a+v*b)^2) := by
    nlinarith only [sq_nonneg (u*(a+u*b)+v*(a+v*b))]
  linarith

variable {ι : Type*}

def score (s : Finset ι) (w A B : ι → ℝ) (x σ : ℝ) :=
  max 0 (∑ i ∈ s, w i*((A i+x*B i)^2/2 - σ*(B i)^2))

theorem lower_probe (s : Finset ι) (w A B : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (x σ t : ℝ) (ht : (t-x)^2 ≤ σ) :
    score s w A B x σ ≤ ∑ i ∈ s, w i*(A i+t*B i)^2 := by
  apply max_le
  · exact sum_nonneg fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (hw i hi)
  nlinarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg (B i)),
    sq_nonneg (A i+(2*t-x)*B i)]

theorem separated_probes (u v : ℝ) (hne : u ≠ v) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ (s : Finset ι) (w A B : ι → ℝ),
      (∀ i ∈ s, 0 ≤ w i) →
      σ * (∑ i ∈ s, w i*(A i^2+B i^2)) ≤ score s w A B u σ + score s w A B v σ := by
  let σ := (u-v)^2/(6*(2+u^2+v^2))
  have hσ : 0 < σ := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by positivity)
  refine ⟨σ,hσ,?_⟩
  intro s w A B hw
  refine le_trans ?_ (add_le_add (le_max_right _ _) (le_max_right _ _))
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_add, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (hw i hi)
  have h : 6*σ*(A i^2+B i^2) ≤ (A i+u*B i)^2+(A i+v*B i)^2 := by
    have hb : 0 < 2+u^2+v^2 := by positivity
    unfold σ
    field_simp
    linarith only [probe_pair u v (A i) (B i)]
  linarith only [h,mul_nonneg hσ.le (sq_nonneg (A i))]

end SlowDirection
