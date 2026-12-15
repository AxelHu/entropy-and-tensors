import SecondTransition.Quantitative

noncomputable section
namespace SecondTransition
open FactorialThreshold Finset
open scoped Classical

variable {w x e d p u B b β δ : ℝ} {h : ℕ}

namespace Profile

variable {I : Finset ℕ} (P : Profile I) {z η : ℝ}

def early (η : ℝ) := I.filter (fun i => P.balance i < 1-η)
def late (η : ℝ) := I.filter (fun i => 1-η ≤ P.balance i)

theorem early_loss (hh : 2 ≤ h) (T : Peak h P.time z) (η : ℝ) :
    profit h P.time z*P.step*η*(∑ i ∈ P.early η, P.e i) ≤
      6*P.time*P.deficit h z := by
  have ha : η*(∑ i ∈ P.early η, P.e i) ≤ ∑ i ∈ I, P.reuseLoss z i := by
    unfold early
    rw [mul_sum,sum_filter]
    apply sum_le_sum
    intro i hi
    unfold reuseLoss
    split
    · rename_i hb
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (P.w i-z)]) (P.e0 i hi)
    exact mul_nonneg (P.e0 i hi) (add_nonneg (sub_nonneg.mpr (P.capped i)) (sq_nonneg _))
  rw [mul_assoc (profit h P.time z*P.step)]
  exact (mul_le_mul_of_nonneg_left ha (mul_nonneg T.winning.le P.step_pos.le)).trans
    (P.quantitative hh T).2.1

theorem late_loss (hη : 0 ≤ η) (hδ : 0 ≤ δ)
    (ht : P.step*(∑ i ∈ I, P.d i) ≤ 1+δ) :
    P.step*(∑ i ∈ P.late η, P.d i) ≤ η+δ := by
  rcases (P.late η).eq_empty_or_nonempty with he|he
  · rw [he,sum_empty,mul_zero]
    exact add_nonneg hη hδ
  obtain ⟨j,hj,hmin⟩ := exists_min_image (P.late η) id he
  have hj' := (mem_filter.mp hj).2
  have hc : 1-η ≤ P.spent j := hj'.trans (min_le_right ..)
  have hu : (∑ i ∈ I with i < j, P.d i) + (∑ i ∈ P.late η, P.d i) ≤ ∑ i ∈ I, P.d i := by
    unfold late
    rw [sum_filter,sum_filter,←sum_add_distrib]
    apply sum_le_sum
    intro i hi
    by_cases h : i < j
    · rw [if_pos h,if_neg (show ¬1-η ≤ P.balance i from fun hh =>
        not_le_of_gt h (hmin i (mem_filter.mpr ⟨hi,hh⟩))),add_zero]
    rw [if_neg h,zero_add]
    split
    · exact le_rfl
    exact P.d0 _ hi
  unfold spent at hc
  linarith only [hc,(mul_le_mul_of_nonneg_left hu P.step_pos.le).trans ht]

lemma balance_mono (i j : ℕ) (hij : i ≤ j) : P.balance i ≤ P.balance j := by
  apply min_le_min le_rfl
  apply mul_le_mul_of_nonneg_left _ P.step_pos.le
  rw [sum_filter,sum_filter]
  apply sum_le_sum
  intro a ha
  by_cases ht : a < i
  · rw [if_pos ht,if_pos (ht.trans_le hij)]
  rw [if_neg ht]
  split
  · exact P.d0 _ ha
  exact le_rfl

end Profile


end SecondTransition
end
