import ProductFlags.Runs

/-! Equality for a single schedule at every cutoff. -/
open Finset
namespace ProductFlags
set_option maxHeartbeats 1200000

noncomputable section

def optimum (Q : ℕ → ℕ → ℝ) (w : ℝ) (N : ℕ) :=
  (Nat.log 2 N : ℝ) * w + Q (block N) N

theorem block_twice {n : ℕ} (hn : 0 < n) :
    block (2*n) = 2*block n ∧ Nat.log 2 (2*n) = Nat.log 2 n + 1 := by
  have h := block_band n hn
  have e : Nat.log 2 (2*n) = Nat.log 2 n + 1 := by
    refine Nat.log_eq_of_pow_le_of_lt_pow h.2 ?_
    rw [pow_succ _ (Nat.log 2 n+1)]
    change 2*n < block n * 2
    omega
  exact ⟨by unfold block; rw [e,pow_succ _ (Nat.log 2 n+1),mul_comm],e⟩

theorem exact_total (Q : ℕ → ℕ → ℝ) (w : ℝ)
    (h₀ : ∀ n : ℕ, 1 ≤ n → Q (2*n) n = 0) (h₁ : ∀ n : ℕ, 1 ≤ n → Q n n = w)
    {N : ℕ} (hn : 1 ≤ N) : total Q block N = optimum Q w N := by
  induction N, hn using Nat.le_induction with
  | base => simp [total,optimum,block,show Q 2 1 = 0 from h₀ 1 le_rfl]
  | succ n e ih =>
    unfold total optimum at ih ⊢
    rw [sum_Ico_succ_top e,ih]
    by_cases hn : n+1 < block n
    · have t := same_block (Nat.le_succ n) hn
      have ib : block (n+1) = block n := by unfold block; rw [t]
      rw [ib,t]
      ring
    · obtain ⟨eq,lg⟩ := new_block e hn
      have ib : block (n+1) = 2*(n+1) := by
        unfold block at eq ⊢
        rw [lg,pow_succ _ (Nat.log 2 n+1),← eq,mul_comm]
      have j : Q (block n) (n+1) = w := by rw [← eq,h₁ _ (by omega)]
      rw [ib, lg, j, h₀ _ (by omega)]
      push_cast
      ring

theorem beats {d : ℕ → ℕ} (h : Schedule d) (Q : ℕ → ℕ → ℝ) (w : ℝ)
    (h₀ : ∀ n : ℕ, 1 ≤ n → Q (2*n) n = 0) (h₁ : ∀ n : ℕ, 1 ≤ n → Q n n = w)
    (seg : ∀ a b D : ℕ, 1 ≤ a → a ≤ b → 2*a ≤ D → b ≤ D →
      Q D b - Q D a ≤ optimum Q w b - optimum Q w a)
    {N : ℕ} (hn : 1 ≤ N) : total Q d N ≤ total Q block N := by
  rw [exact_total Q w h₀ h₁ hn]
  apply by_runs h Q _ _ seg hn
  simp [optimum,block,show Q 2 1 = 0 from h₀ 1 le_rfl]
end

end ProductFlags
