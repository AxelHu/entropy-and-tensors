import ChannelFlags.Envelope

/-! All the finite stochastic and mean bounds survive passage to the envelope. -/
open Finset
namespace ChannelFlags
set_option maxHeartbeats 1200000

noncomputable section
open ProductFlags Real

theorem Regular.late {d : ℕ → ℕ} (h : Regular d) (N : ℕ) :
    ∃ n ≥ N, 2*n ≤ d n := by
  obtain ⟨n,hn,hg⟩ := h.schedule.late N
  exact ⟨n,hn,hg.trans (h.lower n)⟩

theorem Regular.mean_bound {d : ℕ → ℕ} (h : Regular d) {N : ℕ} (hn : 1 ≤ N) :
    minimal N ≤ integrated d N := by
  apply le_trans (h.schedule.optimal hn).1
  apply Finset.sum_le_sum
  intro j _
  exact div_le_div_of_nonneg_right (by exact_mod_cast h.lower j) (by positivity)

private theorem step_order {a b j : ℕ} (p : 0 < a) (ab : a ≤ b)
    (hj : 1 ≤ j) (r : ℝ) :
    test r b (j+1) - test r b j ≤ test r a (j+1) - test r a j := by
  have e₁ := log_le_log (show 0 < (a:ℝ) by exact_mod_cast p)
    (show (a:ℝ) ≤ b by exact_mod_cast ab)
  have e₂ := log_le_log (show 0 < (j:ℝ) by exact_mod_cast hj)
    (show (j:ℝ) ≤ ((j+1:ℕ):ℝ) by exact_mod_cast Nat.le_succ j)
  unfold test
  simp only [max_def]
  split_ifs <;> linarith

theorem Regular.optimal {d : ℕ → ℕ} (h : Regular d) {N : ℕ} (hn : 1 ≤ N) :
    minimal N ≤ integrated d N ∧
    ∀ r : ℝ, 1 ≤ r → r ≤ 2 → total (test r) d N ≤ optimum (test r) (log r) N := by
  refine ⟨h.mean_bound hn,?_⟩
  intro r hr ht
  apply le_trans _ ((h.schedule.optimal hn).2 r hr ht)
  apply Finset.sum_le_sum
  intro j e
  exact step_order (Nat.le_trans (Nat.succ_pos j) (h.schedule.space j)) (h.lower j)
    (mem_Ico.mp e).1 r
end
end ChannelFlags
