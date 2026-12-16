import AnalyticThickness.Truncated

/-! Geometric decay of the cost along a sequence of jet orders. -/
open Finset
namespace AnalyticThickness
set_option maxHeartbeats 1200000

noncomputable section

structure Levels (N : ℕ) where
  u : ℕ → ℝ
  d : ℕ → ℕ → ℝ
  U : ℕ → ℝ
  A : ℕ → ℝ
  B : ℕ → ℝ
  Q : ℝ
  C : ℝ
  base : 0 ≤ Q
  coeff : 0 ≤ C
  nonneg : ∀ t < N, 0 ≤ u t
  initial : ∀ i, d i 0 ≤ Q
  pos : ∀ i t, 0 ≤ d i t
  mono : ∀ i t, d (i+1) t ≤ d i t
  step : ∀ i t, t < N → d i (t+1) - d i t ≤ B i - u t
  speed : ∀ i t, t < N → U i ≤ d i t → A i ≤ u t
  ub : ∀ i, 0 ≤ U i
  bd : ∀ i, 0 ≤ B i
  gap : ∀ i, 2 * (U i + B (i+1)) ≤ U (i+1)
  top : ∀ i, 2 * B (i+1) ≤ C * A i
  bottom : ∀ i, 4 * B (i+1) ≤ A (i+2)

namespace Levels
variable {N : ℕ} (l : Levels N)

def cost (i : ℕ) : ℝ := weight N l.u (l.d i) (l.U i)
def factor : ℝ := l.C / (l.C + 1/2)

theorem range_factor : 0 ≤ l.factor ∧ l.factor < 1 := by
  have q := l.coeff
  unfold factor
  exact ⟨div_nonneg q (by linarith), (div_lt_one (by linarith : 0 < l.C + 1/2)).mpr (by linarith)⟩

theorem test (i t : ℕ) (h : l.U (i+1) ≤ l.d (i+1) t) : l.U i ≤ l.d i t := by
  linarith [l.gap i,l.mono i t,l.ub i,l.bd (i+1)]

theorem decrease (i : ℕ) : l.cost (i+1) ≤ l.cost i := by
  unfold cost weight
  apply sum_le_sum
  intro t ht
  split_ifs with h g g
  · exact le_rfl
  · exact False.elim (g (l.test i t h))
  · exact l.nonneg t (mem_range.mp ht)
  · exact le_rfl

theorem coarse (i : ℕ) :
    l.cost (i+2) ≤ weight N (fun _ => 2*l.B (i+1)) (l.d i) (l.U i) + 2*l.Q := by
  refine (l.decrease (i+1)).trans ?_
  exact (charge (l.bd _) (l.ub i) (l.gap i) N l.nonneg (l.pos _) (l.mono i)
    (l.step (i+1))).trans (by linarith [l.initial (i+1)])

theorem split (i : ℕ) :
    weight N (fun _ => 2*l.B (i+1)) (l.d i) (l.U i) ≤
    l.C * (l.cost i - l.cost (i+2)) + (1/2)*l.cost (i+2) := by
  unfold cost weight
  rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro t ht
  have h := mem_range.mp ht
  split_ifs with g k k
  · linarith [l.speed (i+2) t h k,l.bottom i]
  · have a := mul_le_mul_of_nonneg_left (l.speed i t h g) l.coeff
    linarith [l.top i]
  · exact False.elim (g (l.test i t (l.test (i+1) t k)))
  · simp

theorem drop_two (i : ℕ) :
    l.cost (i+2) - 4*l.Q ≤ l.factor * (l.cost i - 4*l.Q) := by
  unfold factor
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith [l.coeff] : 0 < l.C + 1/2)]
  linarith [l.coarse i,l.split i]

theorem start : l.cost 0 ≤ l.B 0 * N + l.Q := by
  have a : l.cost 0 ≤ ∑ t ∈ range N, l.u t := by
    unfold cost weight
    apply sum_le_sum
    intro t ht
    split
    · exact le_rfl
    · exact l.nonneg t (mem_range.mp ht)
  have b := Finset.sum_le_sum (s := range N) (fun t ht => l.step 0 t (mem_range.mp ht))
  rw [sum_range_sub, sum_sub_distrib, sum_const,card_range,nsmul_eq_mul] at b
  linarith [l.pos 0 N,l.initial 0]

theorem budget (m : ℕ) : l.cost (2*m) ≤ l.factor^m * (l.B 0 * N) + 4*l.Q := by
  induction m with
  | zero => simp only [mul_zero,pow_zero,one_mul]; linarith [l.start,l.base]
  | succ m ih =>
    rw [Nat.mul_succ,pow_succ]
    have h := mul_le_mul_of_nonneg_left ih l.range_factor.1
    linarith [l.drop_two (2*m)]
end Levels
end

end AnalyticThickness
