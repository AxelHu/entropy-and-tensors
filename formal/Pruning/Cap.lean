import Pruning.Clamp

/-! One branching decision. Deep recursion passes through heavy children only. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

open scoped Classical
variable {I : Type} [Fintype I]

theorem cap_law (K : ℕ) {G m : ℝ} (hg : 1 ≤ G) (hm : 0 < m)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hk : (#(alive p) : ℝ) ≤ K * G)
    (ht : ∑ i, p i ≤ K * m) :
    ∃ L : Mix (I → ℝ), L.all (LocalCap (2*K) G m p) ∧
      (∀ i, L.avg (fun g => g i) = 1) ∧
      (∀ i j, i ≠ j → L.avg (fun g => g i*g j) ≤ 1) := by
  have hg' : 0 < G := zero_lt_one.trans_le hg
  obtain ⟨w,h0,hs,hz⟩ := clamp K hg hm p hp hk ht
  obtain ⟨L,hL,h1,h2⟩ := rounding w h0 hs
  have hw i := (h0 i).1
  have hw' (i : I) (hi : p i ≠ 0) := (inv_pos.mpr hg').trans_le (hz i hi).1
  let f := fun (q : I → ℝ) i => if p i = 0 then (1:ℝ) else q i * (w i)⁻¹
  have e (i : I) : (L.map f).avg (fun g => g i) = 1 := by
    rw [Mix.map_avg]
    by_cases hi : p i = 0
    · simp only [f,hi,if_true,Mix.const]
    · simp only [f,hi,if_false,Mix.right,h1,mul_inv_cancel₀ (hw' i hi).ne']
  refine ⟨L.map f,Mix.change hL ?_,e,?_⟩
  · intro q hq
    have gf (i : I) (hi : p i ≠ 0) : f q i ≤ (w i)⁻¹ := by
      simp only [f,hi,if_false]
      exact mul_le_of_le_one_left (inv_nonneg.mpr (hw i)) (hq.1 i).2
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
    · intro i
      by_cases hi : p i = 0
      · simpa [f,hi] using hg
      refine (gf i hi).trans ?_
      simpa using one_div_le_one_div_of_le (inv_pos.mpr hg') (hz i hi).1
    · intro i h
      by_cases hi : p i = 0
      · rw [hi,mul_zero];exact hm.le
      refine (mul_le_mul_of_nonneg_right (gf i hi) (hp i)).trans ?_
      rw [← div_eq_inv_mul,div_le_iff₀ (hw' i hi),mul_comm]
      apply (div_le_iff₀ hm).mp
      simpa only [min_eq_right ((div_le_one hm).mpr h)] using (hz i hi).2
    · intro i h
      have hi := (hm.trans h).ne'
      refine (gf i hi).trans ?_
      apply inv_le_one_of_one_le₀
      simpa only [min_eq_left ((one_le_div hm).mpr h.le)] using (hz i hi).2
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

end Pruning
