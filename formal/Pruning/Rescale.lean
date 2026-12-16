import Pruning.Rounding
import Pruning.Concavity

/-! Unbiased rescaling at a branch with arbitrary incoming mass. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

open scoped Classical
variable {I : Type} [Fintype I]

theorem scaled_absorb {a T y x : ℝ} (ha : 0 < a) (hu : a < 1)
    (hx : 0 ≤ x) (hl : x ≤ y) (hz : y ≤ T) :
    T^(1-a)*x^a + a*(y-x) ≤ T^(1-a)*y^a := by
  rcases ((hx.trans hl).trans hz).eq_or_lt with ht|ht
  · have h : y = x := by linarith
    rw [h,sub_self,mul_zero,add_zero]
  have H := mul_le_mul_of_nonneg_left
    (absorb ha hu (div_nonneg hx ht.le : 0 ≤ x/T)
      (div_le_div_of_nonneg_right hl ht.le) ((div_le_one ht).mpr hz)) ht.le
  rw [Real.div_rpow hx ht.le,Real.div_rpow (hx.trans hl) ht.le] at H
  have he : T = T^(1-a) * T^a := (mass_power ht.le).symm
  have hr := Real.rpow_pos_of_pos ht a
  have e (z : ℝ) : T * (z^a / T^a) = T^(1-a)*z^a := by
    rw [← mul_div_assoc,div_eq_iff hr.ne']; nth_rw 1 [he]; ring
  rw [mul_add,e,e,show T*(a*(y/T - x/T)) = a*(y-x) by field_simp] at H
  exact H

theorem rescale {p w : I → ℝ} {t : ℝ} {K : ℕ}
    (hw : ∀ i, 0 ≤ w i) (hw' : ∀ i, p i ≠ 0 → 0 < w i)
    {M : ℝ} (hM : 0 ≤ M) (ht : 0 < t) (eq : ∀ i, (p i)^t = w i * M)
    {L : Mix (I → ℝ)}
    (hL : L.all (fun q => (∀ i, 0 ≤ q i ∧ q i ≤ 1) ∧ #(alive q) ≤ K))
    (h1 : ∀ i, L.avg (fun q => q i) = w i)
    (h2 : ∀ i j, i ≠ j → L.avg (fun q => q i*q j) ≤ w i*w j) :
    ∃ G : Mix (I → ℝ), G.all (fun g =>
       (∀ i, 0 ≤ g i) ∧ #(univ.filter fun i => p i ≠ 0 ∧ g i ≠ 0) ≤ K) ∧
      (∀ i, G.avg (fun g => g i) = 1) ∧
      (∀ i j, i ≠ j → G.avg (fun g => g i*g j) ≤ 1) ∧
      (∀ i, G.avg (fun g => g i*g i) * (p i)^t ≤ M) := by
  let f := fun (q : I → ℝ) i => if p i = 0 then (1:ℝ) else q i * (w i)⁻¹
  have e (i : I) : (L.map f).avg (fun g => g i) = 1 := by
    rw [Mix.map_avg]
    by_cases hi : p i = 0
    · simp only [f,hi,if_true,Mix.const]
    · simp only [f,hi,if_false,Mix.right,h1,mul_inv_cancel₀ (hw' i hi).ne']
  refine ⟨L.map f,Mix.change hL ?_,e,?_,?_⟩
  · intro q hq
    constructor
    · intro i
      dsimp [f]
      split
      · exact zero_le_one
      exact mul_nonneg (hq.1 i).1 (inv_nonneg.mpr (hw i))
    · refine le_trans (card_le_card ?_) hq.2
      intro i hi
      have hv := (mem_filter.mp hi).2
      refine mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (hq.1 i).1 ?_⟩
      intro h
      exact hv.2 (by simp [f,hv.1,←h])
  · intro i j hij
    rw [Mix.map_avg]
    by_cases hi : p i = 0
    · have he := e j
      rw [Mix.map_avg] at he
      simpa only [f,hi,if_true,one_mul] using he.le
    by_cases hj : p j = 0
    · have he := e i
      rw [Mix.map_avg] at he
      simpa only [f,hj,if_true,mul_one] using he.le
    simp only [f,hi,hj,if_false,mul_mul_mul_comm _ (w i)⁻¹ _ (w j)⁻¹,Mix.right]
    refine (mul_le_mul_of_nonneg_right (h2 i j hij)
      (mul_nonneg (inv_nonneg.mpr (hw i)) (inv_nonneg.mpr (hw j)))).trans ?_
    rw [mul_mul_mul_comm,mul_inv_cancel₀ (hw' i hi).ne',mul_inv_cancel₀ (hw' j hj).ne',one_mul]
  · intro i
    by_cases hi : p i = 0
    · rw [hi,Real.zero_rpow ht.ne',mul_zero]
      exact hM
    have hq : L.avg (fun q => q i * q i) ≤ w i := by
      rw [← h1]
      exact Mix.lower hL fun q h => mul_le_of_le_one_right (h.1 i).1 (h.1 i).2
    rw [Mix.map_avg,eq]
    simp only [f,hi,if_false,mul_mul_mul_comm _ (w i)⁻¹ _ (w i)⁻¹,Mix.right]
    have hh := hw' i hi
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq
      (mul_nonneg (inv_nonneg.mpr hh.le) (inv_nonneg.mpr hh.le))) (mul_nonneg hh.le hM)).trans ?_
    exact le_of_eq (by field_simp)

end Pruning
