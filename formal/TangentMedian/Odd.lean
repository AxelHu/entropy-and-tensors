import TangentMedian.Format

/-! Cubical odd formats. The order matches the independent lower
bound of Zhou's Theorem 5.26, not an assertion about its best constant. -/

noncomputable section
namespace TangentMedian
open Finset
open Set (Icc)

lemma odd_weights (m : ℕ) : Format (fun _ : Fin (2*m+1) => 1/(2*(m:ℝ)+1))
    (1/(2*(2*(m:ℝ)+1))) := by
  have he : 0 < 2*(m:ℝ)+1 := by positivity
  refine ⟨fun _ => by positivity,?_,by positivity,?_⟩
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    field_simp
  · intro I hI
    rw [sum_const,nsmul_eq_mul] at hI ⊢
    have h : 2*(I.card:ℝ) ≤ 2*(m:ℝ)+1 := by field_simp at hI;linarith
    have hh : 2*I.card ≤ 2*m+1 := by exact_mod_cast h
    have hi : (I.card:ℝ) ≤ m := by exact_mod_cast (show I.card ≤ m by omega)
    field_simp
    linarith

theorem odd_upper (m : ℕ) {D H : ℝ} (f : Fin (2*m+1) → ℝ → ℝ)
    (R : ∀ i, Rail D (f i)) (diam : ∀ i, f i 0 ≤ D ∧ f i D ≤ D)
    (T : ∀ t ∈ Icc 0 D, H ≤ ∑ i, f i t)
    (bary : H ≤ (2*(m:ℝ)+1)*(1/2-(1-D)/4)) :
    H ≤ m+(9/2)/(2*(m:ℝ)+1) := by
  have he : 0 < 2*(m:ℝ)+1 := by positivity
  have hb : H/(2*(m:ℝ)+1) ≤ 1/2-(1-D)/4 := (div_le_iff₀' he).mpr bary
  have hp : SegmentTest (fun _ => 1/(2*(m:ℝ)+1)) D (H/(2*(m:ℝ)+1)) f := by
    intro t ht
    rw [← mul_sum,div_eq_mul_one_div H,mul_comm H]
    exact mul_le_mul_of_nonneg_left (T _ ht) (by positivity)
  have h := quadratic_defect (odd_weights m) R diam hp hb
  field_simp at h ⊢
  linarith

theorem odd_lower (x : ℝ) (hx : 1 ≤ x) :
    x+1/(8*x) < x^2 / Real.sqrt (x^2-1/4) := by
  have hp : 0 < x := by linarith
  have hq : 0 < x^2-1/4 := by nlinarith
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr hq)]
  have h : ((x+1/(8*x))*Real.sqrt (x^2-1/4))^2 < (x^2)^2 := by
    rw [mul_pow,Real.sq_sqrt hq.le]
    field_simp
    nlinarith only [sq_nonneg x]
  nlinarith only [h,sq_nonneg x]

end TangentMedian
