import AssignedGaps.Spacing

/-! The sparse tail of a multicolour two-clock schedule: a single insertion. -/
open Finset
namespace AssignedGaps
set_option maxHeartbeats 1200000

noncomputable section
open scoped Classical

def offer (S : ℕ → Times) (q : ℕ → ℤ) (R : ℤ) (j : ℕ) : Times :=
  {t | ∀ i < j, t ∉ closeTo (S i) 0 R ∧ t ∉ closeTo (S i) (q i-q j) R}

theorem conflicts_sum (S : ℕ → Times) (q : ℕ → ℤ) (R : ℤ) (j : ℕ) (t : ℤ) :
    1 ≤ hit (offer S q R j) t + ∑ i ∈ range j,
        (hit (closeTo (S i) 0 R) t + hit (closeTo (S i) (q i-q j) R) t) := by
  have hn i (_ : i ∈ range j) := add_nonneg (hit_nn (closeTo (S i) 0 R) t)
      (hit_nn (closeTo (S i) (q i-q j) R) t)
  by_cases ht : t ∈ offer S q R j
  · rw [hit_yes ht]; exact le_add_of_nonneg_right (sum_nonneg hn)
  rw [hit_no ht,zero_add]
  simp only [offer,Set.mem_setOf_eq] at ht
  push Not at ht
  obtain ⟨i,hi,h⟩ := ht
  refine le_trans ?_ (single_le_sum hn (mem_range.mpr hi))
  by_cases he : t ∈ closeTo (S i) 0 R
  · rw [hit_yes he];exact le_add_of_nonneg_right (hit_nn _ _)
  · rw [hit_yes (h he),hit_no he,zero_add]

theorem offer_count {R : ℤ} {S : ℕ → Times} {r C : ℕ → ℝ}
    {j : ℕ} (hR : 0 < R) (hf : ∀ i < j, Fits (S i) (r i) (C i))
    (q : ℕ → ℤ) {a b : ℤ} (hab : a ≤ b) :
    b-(a:ℝ) ≤ count (offer S q R j) a b +
     4*R*((∑ i ∈ range j,r i)*(b-(a:ℝ)) + ∑ i ∈ range j,C i) := by
  calc b-(a:ℝ)
       _ = ∑ _ ∈ Ico a b, (1:ℝ) := by rw [sum_const,nsmul_eq_mul,mul_one,card_len hab]
       _ ≤ ∑ t ∈ Ico a b, (hit (offer S q R j) t + ∑ i ∈ range j,
           (hit (closeTo (S i) 0 R) t + hit (closeTo (S i) (q i-q j) R) t)) :=
           sum_le_sum fun t _ => conflicts_sum S q R j t
       _ ≤ _ := by
          rw [sum_add_distrib,sum_comm (s:=Ico a b) (t:=range j)]
          apply add_le_add le_rfl
          rw [Finset.sum_mul,← sum_add_distrib,Finset.mul_sum]
          apply sum_le_sum;intro i hi
          rw [sum_add_distrib]
          have h := hf i (mem_range.mp hi)
          exact (add_le_add (nearby_fit h hR hab 0) (nearby_fit h hR hab (q i-q j))).trans
             (le_of_eq (by ring))

def budget (n : ℕ) : ℝ := 5^n

theorem budget_sum (j : ℕ) : 4 * (∑ i ∈ range j, budget i) + 1 = budget j := by
  induction j with
  | zero => simp [budget]
  | succ j ih =>
    rw [sum_range_succ]
    have h : budget (j+1) = budget j*5 := by simp [budget,pow_succ]
    linarith

theorem tail_step {R : ℤ} {S : ℕ → Times} {r : ℕ → ℝ} {j : ℕ}
    (hR : 0 < R) (hr : ∀ i, 0 ≤ r i)
    (hcost : (∑ i ∈ range (j+1),r i)* (20*R) ≤ 1)
    (hf : ∀ i < j, Fits (S i) (r i) (budget i)) (q : ℕ → ℤ) :
    ∃ T : Times, T ⊆ offer S q R j ∧ Fits T (r j) (budget j) ∧ Spaced T R := by
  have hRp : 0 < (R:ℝ) := by exact_mod_cast hR
  rw [←budget_sum]
  apply thin hR (hr j)
  intro a b hab
  apply (le_div_iff₀ hRp).mpr
  have hh := offer_count hR hf q hab
  rw [sum_range_succ] at hcost
  have hb : 0 ≤ (b:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast hab)
  have hu : 4*R*(∑ i ∈ range j, r i)+R*r j ≤ 1 := by
    have he := sum_nonneg (s:=range j) (fun i _ => hr i)
    linarith [mul_nonneg hRp.le he,mul_nonneg hRp.le (hr j)]
  linarith [mul_le_mul_of_nonneg_right hu hb]
end

end AssignedGaps
