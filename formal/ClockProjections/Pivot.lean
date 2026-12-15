import ClockProjections.Split

/-! Elimination of one predicted coordinate with explicit bounds for the next frame. -/

noncomputable section
namespace ClockProjections
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

variable {B : Frame ι} {x v : Row ι} {j : ι} {P δ : ℝ} {J : Finset ι}

def pivot (B : Frame ι) (v : Row ι) (j : ι) : Frame ι :=
  fun i k => B i k - (B i j / v j) * v k

omit [Fintype ι] in
lemma pivot_free (hf : Free B J) (hz : ∀ k, k ∉ J → v k = 0) (hj : v j ≠ 0) :
    Free (pivot B v j) (J.erase j) := by
  intro i k h
  by_cases hkj : k = j
  · subst k
    simp [pivot,hj]
  · have hk : k ∉ J := fun hh => h (mem_erase.mpr ⟨hkj,hh⟩)
    simp [pivot,hf i k hk,hz k hk]

lemma error_pivot (B : Frame ι) (v x : Row ι) (j i : ι) :
    error (pivot B v j) x i =
      error B x i + B i j / v j * evalR v x := by
  simp only [error, fit, pivot, evalR, sub_mul, mul_sum, mul_assoc, sum_sub_distrib]
  ring

omit [Fintype ι] in
lemma pivot_coeff (hp : 0 < P) (hB : ∀ i, Small (B i) P)
    (hj : 1/P^7 < ‖v j‖) (i : ι) : ‖B i j / v j‖ ≤ P^8 := by
  rw [norm_div]
  calc
    _ ≤ P / (1/P^7) := by gcongr; exact hB i j
    _ = P^8 := by field_simp

lemma reserve (hp : 2 ≤ P) : P + P^8 * (2 * P^3) ≤ P^13 := by
  have h₁ : 1 ≤ P := by linarith only [hp]
  have h₂ : P ≤ P^11 := le_self_pow₀ h₁ (by decide)
  have h₃ : (3:ℝ) ≤ P^2 := by nlinarith only [hp]
  calc
    _ ≤ 3*P^11 := by linarith only [h₂]
    _ ≤ P^2*P^11 := mul_le_mul_of_nonneg_right h₃ (by positivity)
    _ = _ := by ring

omit [Fintype ι] in
lemma pivot_height (hp : 2 ≤ P) (hB : ∀ i, Small (B i) P)
    (hv : Small v (P^3)) (hj : 1/P^7 < ‖v j‖) :
    ∀ i, Small (pivot B v j i) (P^13) := by
  have hp' : 0 < P := by linarith only [hp]
  intro i k
  unfold pivot
  refine (norm_sub_le _ _).trans (le_trans ?_ (reserve hp))
  rw [norm_mul]
  exact add_le_add (hB i k) (mul_le_mul (pivot_coeff hp' hB hj i)
    ((hv k).trans (by linarith only [show 0 ≤ P^3 by positivity]))
    (norm_nonneg _) (by positivity))

lemma pivot_predict (hp : 2 ≤ P) (hd : 0 ≤ δ) (hB : ∀ i, Small (B i) P)
    (h : Predicts B x P δ) (hj : 1/P^7 < ‖v j‖)
    (hs : ‖evalR v x‖ ≤ 2 * P^3 * δ) : Predicts (pivot B v j) x (P^13) δ := by
  have hp' : 0 < P := by linarith only [hp]
  intro i
  rw [error_pivot]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add (h i)
    (mul_le_mul (pivot_coeff hp' hB hj i) hs (norm_nonneg _) (by positivity))).trans ?_
  convert mul_le_mul_of_nonneg_right (reserve hp) hd using 1
  ring

end ClockProjections
