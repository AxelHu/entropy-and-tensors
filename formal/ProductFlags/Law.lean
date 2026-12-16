import ProductFlags.Exact

/-! The finite logarithmic distribution, integrated exactly inside each unit interval. -/
open Finset
namespace ProductFlags
set_option maxHeartbeats 1200000

noncomputable section
open Real

def test (r : ℝ) (D n : ℕ) : ℝ := max 0 (log r + log n - log D)

theorem test_low (r : ℝ) (hr : 0 < r) (ht : r ≤ 2) (n : ℕ) (hn : 1 ≤ n) :
    test r (2*n) n = 0 := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  unfold test
  push_cast
  rw [log_mul (by norm_num) hn'.ne']
  exact max_eq_left (by linarith [log_le_log hr ht])

theorem test_high (r : ℝ) (hr : 1 ≤ r) (n : ℕ) (_ : 1 ≤ n) :
    test r n n = log r := by
  unfold test
  rw [add_sub_cancel_right,max_eq_right (log_nonneg hr)]

private theorem line_budget {x y z f g u l : ℝ}
    (_hu : 0 ≤ u) (_hl : u ≤ l) (hx : f ≤ x) (hy : y ≤ g + l)
    (hxy : x ≤ y) (h₁ : x+l ≤ z) (_h₂ : y ≤ z)
    (e : f = g) :
    max 0 (u+y-z) - max 0 (u+x-z) ≤
      max 0 (u+y-(g+l)) - max 0 (u+x-(f+l)) := by
  subst g
  simp only [max_def]
  split_ifs <;> linarith

private theorem next_budget {x y z f u l : ℝ}
    (hu : 0 ≤ u) (_hl : u ≤ l) (hx : f ≤ x) (_hy : y ≤ f + l + l)
    (hx' : x ≤ f + l) (hy' : f + l ≤ y) (h₁ : x+l ≤ z) (h₂ : y ≤ z) :
    max 0 (u+y-z) - max 0 (u+x-z) ≤
      u + max 0 (u+y-(f+l+l)) - max 0 (u+x-(f+l)) := by
  simp only [max_def]
  split_ifs <;> linarith

private theorem left {n : ℕ} (hn : 1 ≤ n) :
    (Nat.log 2 n : ℝ)*log 2 ≤ log n ∧ log n ≤ (Nat.log 2 n : ℝ)*log 2 + log 2 := by
  have le : (2 : ℝ)^Nat.log 2 n ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
  have lt : (n : ℝ) < 2 ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h₁ := log_le_log (by positivity) le
  have h₂ := log_le_log hn' lt.le
  rw [log_pow] at h₁ h₂
  push_cast at h₂
  exact ⟨h₁,by linarith⟩

private theorem block_log (n : ℕ) :
    log (block n) = (Nat.log 2 n : ℝ)*log 2 + log 2 := by
  unfold block
  push_cast
  rw [log_pow]
  push_cast
  ring

private theorem law_run (r : ℝ) (hr : 1 ≤ r) (ht : r ≤ 2)
    (a b D : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hd : 2*a ≤ D) (hb : b ≤ D) :
    test r D b - test r D a ≤ optimum (test r) (log r) b - optimum (test r) (log r) a := by
  have e₁ := left ha
  have e₂ := left (ha.trans hab)
  have pa : 0 < (a : ℝ) := by exact_mod_cast ha
  have hxy := log_le_log pa (show (a:ℝ) ≤ b by exact_mod_cast hab)
  have h₁ := log_le_log (by positivity) (show 2*(a:ℝ) ≤ D by exact_mod_cast hd)
  rw [log_mul (by norm_num) pa.ne',add_comm] at h₁
  have h₂ := log_le_log (by exact_mod_cast ha.trans hab : 0 < (b:ℝ))
    (show (b:ℝ) ≤ D by exact_mod_cast hb)
  have hu := log_nonneg hr
  have hl := log_le_log (show 0 < r by linarith) ht
  have e := Nat.log_mono_right (b := 2) hab
  unfold optimum test
  rw [block_log,block_log]
  rcases eq_or_lt_of_le e with t|t
  · have i := line_budget hu hl e₁.1 e₂.2 hxy h₁ h₂ (by rw [t])
    rw [t] at i ⊢
    linarith
  by_cases t₁ : Nat.log 2 b = Nat.log 2 a + 1
  · rw [t₁] at e₂ ⊢
    push_cast at e₂ ⊢
    have i := next_budget hu hl e₁.1 (by linarith : log b ≤
      (Nat.log 2 a : ℝ)*log 2 + log 2 + log 2) e₁.2 (by linarith) h₁ h₂
    rw [add_mul,one_mul,add_mul,one_mul]
    linarith
  have ge : (Nat.log 2 a : ℝ) + 2 ≤ Nat.log 2 b := by
    exact_mod_cast (show Nat.log 2 a + 2 ≤ Nat.log 2 b by omega)
  have add := mul_le_mul_of_nonneg_right ge hu
  have hi : max 0 (log r + log b - log D) ≤ log r := max_le hu (by linarith)
  have hj : max 0 (log r + log a - ((Nat.log 2 a : ℝ)*log 2 + log 2)) ≤ log r :=
    max_le hu (by linarith)
  linarith [le_max_left 0 (log r + log a - log D),
    le_max_left 0 (log r + log b - ((Nat.log 2 b : ℝ)*log 2 + log 2))]

theorem law {d : ℕ → ℕ} (h : Schedule d) {r : ℝ} (hr : 1 ≤ r) (ht : r ≤ 2)
    {N : ℕ} (hn : 1 ≤ N) : total (test r) d N ≤ total (test r) block N :=
  beats h _ (log r) (test_low r (by linarith) ht) (test_high r hr) (law_run r hr ht) hn
end

end ProductFlags
