import AffineOverlap.Shell

/-! Finite dyadic summation for energy estimates. -/
noncomputable section
namespace AffineOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

def q (t : ℕ) : ℝ := (1/2)^t

lemma q_pos (t : ℕ) : 0 < q t := by unfold q; positivity

lemma q_one (t : ℕ) : q t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

lemma q_step (t : ℕ) : 2*q (t+1) = q t := by
  rw [q,q,pow_succ]
  ring

lemma q_inv (t : ℕ) : 2^t * q t = 1 := by
  rw [q, ← mul_pow]
  norm_num

lemma hit_nn (r z : ℝ) : 0 ≤ hit r z := by unfold hit; split <;> norm_num

def bins (a m : ℕ) (z : ℝ) := ∑ i ∈ range m, q (a+i) * hit (q (a+i+1)) z

lemma first_bin (a m : ℕ) (z : ℝ) :
    bins a (m+1) z = bins (a+1) m z + q a * hit (q (a+1)) z := by
  unfold bins
  rw [sum_range_succ']
  refine congrArg (· + _) (sum_congr rfl fun i _ => ?_)
  rw [show a+(i+1)=a+1+i from by omega]

lemma bins_nn (a m : ℕ) (z : ℝ) : 0 ≤ bins a m z :=
  sum_nonneg fun _ _ => mul_nonneg (q_pos _).le (hit_nn _ _)

lemma small_bins (a m : ℕ) (z : ℝ) (hz : z ≤ q a) :
    z ≤ bins a m z + q (a+m) := by
  induction m generalizing a with
  | zero => simpa [bins]
  | succ m ih =>
    rw [first_bin]
    by_cases hq : q (a+1) < z
    · rw [hit,if_pos hq,mul_one]
      linarith [bins_nn (a+1) m z, q_pos (a+m.succ)]
    · have hg := ih (a+1) (not_lt.mp hq)
      rw [hit,if_neg hq,mul_zero,add_zero,show a + m.succ = a+1+m from by omega]
      exact hg

lemma all_bins (a m : ℕ) (z : ℝ) :
    z ≤ bins a m z + q (a+m) + 2^a*z^2 := by
  by_cases hz : z ≤ q a
  · exact le_add_of_le_of_nonneg (small_bins a m z hz) (by positivity)
  have hl := mul_le_mul_of_nonneg_left (le_of_not_ge hz) (by positivity : (0:ℝ) ≤ 2^a)
  rw [q_inv] at hl
  have hp := (q_pos a).trans (lt_of_not_ge hz)
  have h := mul_le_mul_of_nonneg_right hl hp.le
  apply le_add_of_nonneg_of_le (add_nonneg (bins_nn _ _ _) (q_pos _).le)
  linarith

def budget (a : ℕ) := (2*(a:ℝ)+8)*q a

lemma budget_nn (a : ℕ) : 0 ≤ budget a := by unfold budget q; positivity

theorem bin_budget (a m : ℕ) :
    ∑ i ∈ range m, q (a+i) * ((a+i:ℕ)+3:ℝ) ≤ budget a := by
  induction m generalizing a with
  | zero => simpa only [range_zero,sum_empty] using budget_nn a
  | succ m ih =>
    rw [sum_range_succ']
    have hx : (∑ i ∈ range m, q (a+(i+1)) * ((a+(i+1):ℕ)+3:ℝ)) ≤ budget (a+1) := by
      refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) (ih (a+1))
      rw [show a+(i+1)=a+1+i from by omega]
    refine le_trans (add_le_add_left hx _) ?_
    unfold budget
    simp only [Nat.add_zero,Nat.cast_add,Nat.cast_one,←q_step a]
    exact le_of_eq (by ring)

end AffineOverlap
