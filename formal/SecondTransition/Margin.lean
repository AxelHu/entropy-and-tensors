import SecondTransition.Discount
import SecondTransition.Debit

noncomputable section
namespace SecondTransition
open FactorialThreshold Finset
open scoped Classical

variable {w x e d p u B b β δ : ℝ} {h : ℕ}

lemma allowance_row (hh : 2 ≤ h) (hw : 0 ≤ w) (hwx : w ≤ x) (hx : x ≤ 1)
    (hd : 0 ≤ d) (he : 0 ≤ e) (hc : d+e = 1-x) (hp : 3/4 ≤ p)
    (hp' : p ≤ 1) (hδ : 0 ≤ δ) :
    ranked h w x e - x - e*max 0 (1-B-δ) +
      ((1-p)/factor h)*min x (1-ranked h w x e) ≤
      gain p h w B d e + 4*δ*x := by
  apply le_trans _ (discounted_row hh hw hwx hx hd he hc hp hδ)
  apply add_le_add le_rfl
  have hf := factor_pos hh
  have h0 := debit_bound hh hw hwx hx he (by linarith only [hd,hc])
  apply le_trans (mul_le_mul_of_nonneg_left h0 (div_nonneg (sub_nonneg.mpr hp') hf.le))
  rw [←mul_assoc,div_mul_cancel₀ _ hf.ne']

/-- Strict margin with a shifted completion account. Holding the upper time
β below any covered b suffices; no compactness or cutoff in the width. -/
theorem uniform_margin (hh : 2 ≤ h) (hβ : 0 ≤ β) (hb : β < b) (hc : covered h b) :
    ∃ L : ℝ, 0 < L ∧ ∀ {I : Finset ℕ} (P : Profile I), P.time ≤ β →
      ∀ δ : ℝ, 0 ≤ δ →
      (∑ i ∈ I, P.actual h δ i) + L * (∑ i ∈ I, P.exposure h i) ≤ 4*δ*∑ i ∈ I, P.x i := by
  obtain ⟨p,hp,hp',ha⟩ := allowance hβ hb
  refine ⟨(1-p)/factor h,div_pos (sub_pos.mpr hp') (factor_pos hh),?_⟩
  intro I P ht δ hδ
  have hs : ∀ i ∈ I, P.actual h δ i + (1-p)/factor h * P.exposure h i ≤
      P.rewards p h i + 4*δ*P.x i :=
    fun i hi => allowance_row hh (P.w0 i hi) (P.wx i hi) (P.x1 hi) (P.d0 i hi)
      (P.e0 i hi) (P.total i hi) hp hp'.le hδ
  have hsum := sum_le_sum hs
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum] at hsum
  have hu := nonpos_of_mul_nonpos_right (P.total_discount hh hp hp'.le hb ht ha hc) P.step_pos
  linarith only [hsum,hu]

lemma shift_actual {y z a L : ℝ} (hL : 0 ≤ L) (hL' : L ≤ 1) (ha : 0 ≤ a) (hy : y ≤ z+a) :
    y + L*min x (1-y) ≤ z + L*min x (1-z) + a := by
  rcases le_total y z with h|h
  · have hm : min x (1-y) ≤ min x (1-z)+(z-y) := by
      rw [← min_add_add_right]
      exact min_le_min (by linarith) (by linarith)
    linarith only [mul_le_mul_of_nonneg_left hm hL,ha,
      mul_le_mul_of_nonneg_right hL' (sub_nonneg.mpr h)]
  have hm : min x (1-y) ≤ min x (1-z) := min_le_min le_rfl (by linarith)
  linarith only [mul_le_mul_of_nonneg_left hm hL,hy]


end SecondTransition
end
