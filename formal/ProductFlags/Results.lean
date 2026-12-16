import ProductFlags.MeanRun
import ProductFlags.Law
import ProductFlags.VectorTower
import ProductFlags.SetTower

/-! Closed forms for the distribution and the mean, for all integer cutoffs. -/
open Finset
namespace ProductFlags
set_option maxHeartbeats 1200000

noncomputable section
open Real

def integrated (d : ℕ → ℕ) (N : ℕ) : ℝ :=
  ∑ n ∈ Ico 1 N, (d n : ℝ) / (n * ((n : ℝ)+1))

def minimal (N : ℕ) : ℝ :=
  (Nat.log 2 N : ℝ) + 2 - (2:ℝ)^(Nat.log 2 N + 1) / N

theorem integrated_eq (d : ℕ → ℕ) (N : ℕ) :
    integrated d N = -total reward d N := by
  unfold integrated total reward
  rw [← Finset.sum_neg_distrib]
  refine sum_congr rfl ?_
  intro n h
  have pos := (mem_Ico.mp h).1
  push_cast
  have hn : (n:ℝ) ≠ 0 := by positivity
  field_simp
  ring

theorem optimum_mean {N : ℕ} (hn : 1 ≤ N) :
    integrated block N = minimal N := by
  rw [integrated_eq,exact_total _ _ reward_low reward_high hn]
  unfold optimum minimal reward block
  push_cast
  ring

theorem optimum_law {r : ℝ} (hr : 1 ≤ r) (ht : r ≤ 2) {N : ℕ} (hn : 1 ≤ N) :
    total (test r) block N = optimum (test r) (log r) N :=
  exact_total _ _ (test_low r (by linarith) ht) (test_high r hr) hn

theorem Schedule.optimal {d : ℕ → ℕ} (h : Schedule d) {N : ℕ} (hn : 1 ≤ N) :
    minimal N ≤ integrated d N ∧
    ∀ r : ℝ, 1 ≤ r → r ≤ 2 → total (test r) d N ≤ optimum (test r) (log r) N := by
  refine ⟨?_,fun r hr ht => (law h hr ht hn).trans_eq (optimum_law hr ht hn)⟩
  rw [← optimum_mean hn,integrated_eq,integrated_eq]
  exact neg_le_neg (mean h hn)

theorem attains {d : ℕ → ℕ} (hd : ∀ n, 1 ≤ n → d n = block n) {N : ℕ}
    (hn : 1 ≤ N) : minimal N = integrated d N ∧
    ∀ r : ℝ, 1 ≤ r → r ≤ 2 → total (test r) d N = optimum (test r) (log r) N := by
  have eq (Q : ℕ → ℕ → ℝ) : total Q d N = total Q block N := by
    refine sum_congr rfl ?_
    intro n h
    rw [hd n (mem_Ico.mp h).1]
  rw [← optimum_mean hn,integrated_eq,integrated_eq,eq]
  exact ⟨rfl,fun r hr ht => (eq _).trans (optimum_law hr ht hn)⟩
end

end ProductFlags
