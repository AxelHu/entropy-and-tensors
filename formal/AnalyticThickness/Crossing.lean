import AnalyticThickness.Grid

/-! Finding a visible scale just below a prescribed radius. -/
open Finset
namespace AnalyticThickness
set_option maxHeartbeats 1200000

noncomputable section

namespace Levels
variable {N : ℕ} (l : Levels N)

def depth (t : ℕ) := ∑ i ∈ range t, l.u i
def bill (i t : ℕ) := weight t l.u (l.d i) (l.U i)

theorem depth_inc (t : ℕ) : l.depth (t+1) = l.depth t + l.u t :=
  sum_range_succ _ _

theorem bill_inc (i t : ℕ) : l.bill i (t+1) = l.bill i t +
    (if l.U i ≤ l.d i t then l.u t else 0) :=
  sum_range_succ _ _

theorem bill_pos (i : ℕ) {t : ℕ} (ht : t ≤ N) : 0 ≤ l.bill i t := by
  unfold bill weight
  apply sum_nonneg
  intro u hu
  split
  · exact l.nonneg u (lt_of_lt_of_le (mem_range.mp hu) ht)
  · exact le_rfl

theorem bill_max (i : ℕ) {t : ℕ} (ht : t ≤ N) : l.bill i t ≤ l.cost i := by
  unfold bill cost weight
  apply sum_le_sum_of_subset_of_nonneg (range_mono ht)
  intro u hu _
  split
  · exact l.nonneg u (mem_range.mp hu)
  · exact le_rfl

theorem crossing (i : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (hN : T + l.U i + l.B i + l.cost i < l.depth N) :
    ∃ t < N, l.d i t < l.U i ∧ T ≤ l.depth t ∧
      l.depth t ≤ T + l.U i + l.B i + l.cost i := by
  by_contra failed
  have upper (t : ℕ) (ht : t ≤ N) :
      l.depth t ≤ T + l.U i + l.B i + l.bill i t := by
    induction t with
    | zero =>
      have h := l.bill_pos i ht
      have h0 : l.depth 0 = 0 := by simp [depth]
      linarith [l.ub i,l.bd i]
    | succ t ih =>
      have h := ih (Nat.le_of_succ_le ht)
      have a : t < N := ht
      rw [l.depth_inc, l.bill_inc]
      split
      · linarith
      next g =>
        have lt : l.depth t < T := by
          by_contra! bad
          exact failed ⟨t,a,lt_of_not_ge g,bad,by linarith [l.bill_max i a.le]⟩
        linarith [l.pos i (t+1),l.step i t a,l.bill_pos i a.le]
  exact hN.not_ge (by simpa only [bill,cost] using upper N (le_refl _))

theorem budget_crossing (m : ℕ) {T : ℝ} (hT : 0 ≤ T)
    (hN : T + l.U (2*m) + l.B (2*m) + l.factor^m * (l.B 0 * N) + 4*l.Q < l.depth N) :
    ∃ t < N, l.d (2*m) t < l.U (2*m) ∧ T ≤ l.depth t ∧
      l.depth t ≤ T + l.U (2*m) + l.B (2*m) +
        l.factor^m * (l.B 0 * N) + 4*l.Q := by
  obtain ⟨t,ht,low,lo,hi⟩ := l.crossing (2*m) hT (by linarith [l.budget m])
  exact ⟨t,ht,low,lo,by linarith [l.budget m]⟩
end Levels
end

end AnalyticThickness
