import ClockProjections.Split

/-! Bounds for the possible pivot rows: original observations or transported predictions. -/

noncomputable section
namespace ClockProjections
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

variable {B : Frame ι} {x v D : Row ι} {P δ : ℝ} {J : Finset ι}

lemma pull_bound (hB : ∀ i, Small (B i) P) (hv : Small v P)
    (hp : 0 ≤ P) (hc : (Fintype.card ι : ℝ) ≤ P) :
    Small (pull B v) (P^3) := by
  intro i
  have hcol : Small (fun j => B j i) P := fun j => hB j i
  have := eval_bound hv hcol hp hp hc
  rwa [show P^3 = P*(P*P) by ring]

lemma pull_zero (hf : Free B J) (j : ι) (hj : j ∉ J) : pull B v j = 0 := by
  simp [pull, fun i => hf i j hj]

lemma pull_error (hp : 1 ≤ P) (hc : (Fintype.card ι : ℝ) ≤ P)
    (hd : 0 ≤ δ) (h : Predicts B x P δ) (hv : Small v P)
    (hs : ‖evalR v x‖ ≤ δ) :
    ‖evalR (pull B v) x‖ ≤ 2 * P^3 * δ := by
  have hp' : 0 ≤ P := zero_le_one.trans hp
  rw [eval_residual]
  refine (norm_sub_le _ _).trans ((add_le_add hs
    (eval_bound hv h hp' (mul_nonneg hp' hd) hc)).trans ?_)
  have hh : δ ≤ P^3 * δ := le_mul_of_one_le_left hd (one_le_pow₀ hp)
  linarith only [hh]

omit [Fintype ι] in
lemma defect_bound (hp : 2 ≤ P) (hB : ∀ i, Small (B i) P) (hD : Small D P)
    (i : ι) : Small (defect B D i) (P^3) := by
  have hp' : 0 ≤ P := by linarith only [hp]
  intro j
  rw [defect,norm_mul]
  calc
    _ ≤ P*(P+P) := mul_le_mul (hB i j)
      ((norm_sub_le _ _).trans (add_le_add (hD i) (hD j))) (norm_nonneg _) hp'
    _ = 2*P^2 := by ring
    _ ≤ P*P^2 := mul_le_mul_of_nonneg_right hp (sq_nonneg _)
    _ = P^3 := by ring

omit [Fintype ι] in
lemma defect_zero (hf : Free B J) (i j : ι) (hj : j ∉ J) :
    defect B D i j = 0 := by simp [defect,hf i j hj]

lemma defect_error (hp : 1 ≤ P) (hd : 0 ≤ δ) (h : Predicts B x P δ)
    (h' : Predicts B (D*x) P δ) (hD : Small D P) (i : ι) :
    ‖evalR (defect B D i) x‖ ≤ 2 * P^3 * δ := by
  have hp' : 0 ≤ P := zero_le_one.trans hp
  rw [defect_eq]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  refine (add_le_add (h' i) (mul_le_mul (hD i) (h i) (norm_nonneg _) hp')).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right (le_self_pow₀ hp (by decide : 3 ≠ 0)) hd
  have h₂ := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hp (show 2 ≤ 3 by decide)) hd
  linarith only [h₁,h₂]

end ClockProjections
