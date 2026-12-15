import AffineOverlap.Coupling
import AffineOverlap.Dyadic

/-! Tail probability and first-moment budgets for all couplings with unit jumps. -/
noncomputable section
namespace AffineOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

variable {Ω : Type*} [Fintype Ω] {μ : Law Ω} (D : Path Ω) (P : ℕ → Pairing μ)

def near (n : ℕ) := ∀ j < n, ∀ x y, 0 < (P j).w x y → D.d j x y ≤ 1

lemma entropy_nn (ν : Law Ω) : 0 ≤ ν.H id := by
  rw [H_id]
  refine neg_nonneg.mpr (sum_nonpos fun x _ => ?_)
  exact mul_nonpos_of_nonneg_of_nonpos (ν.nn _)
    (Real.log_nonpos (ν.nn _) ((ν.self_le id _).trans (mass_cap _ _)))

def rate (ν : Law Ω) := 2 * ν.H id / Real.log 2

lemma rate_nn (ν : Law Ω) : 0 ≤ rate ν :=
  div_nonneg (mul_nonneg zero_le_two (entropy_nn ν)) (Real.log_nonneg one_le_two)

lemma local_loss (j : ℕ) (h : ∀ x y, 0 < (P j).w x y → D.d j x y ≤ 1) (t : ℕ) :
    Real.log 2 * (P j).avg (fun x y => hit (q (t+1)) (D.d j x y)) ≤
      2 * ∑ x, μ.p x * loss μ D (q (t+2)) j x := by
  have hm := (P j).mono (f := fun x y => Real.log 2 * hit (2*q (t+2)) (D.d j x y))
    (g := fun x y => loss μ D (q (t+2)) j x + loss μ D (q (t+2)) j y)
    fun x y hp => pair_gap μ D (q_pos _) (q_one _) ((P j).left hp) ((P j).right hp) (h x y hp)
  rw [q_step (t+1), (P j).scale, (P j).add, (P j).first, (P j).second, ←two_mul] at hm
  exact hm

theorem tail_budget (n t : ℕ) (h : near D P n) :
    ∑ j ∈ range n, (P j).avg (fun x y => hit (q (t+1)) (D.d j x y))
        ≤ ((t:ℝ)+3)*rate μ := by
  have hh : 2 ≤ (2:ℝ)^(t+3) * q (t+2) := by
    rw [pow_succ',mul_assoc,q_inv,mul_one]
  have hb := ball_budget μ (D.ball (q (t+2))) (D.ball 2) n (t+3)
    (D.center (q_pos _).le) (D.stretch ((q_one _).trans one_le_two)) (D.lift_ball hh)
  have hl := sum_le_sum (s := range n) fun j hj => local_loss D P j (h j (mem_range.mp hj)) t
  rw [← mul_sum,← mul_sum] at hl
  change (∑ j ∈ range n, ∑ x, μ.p x * loss μ D (q (t+2)) j x) ≤ _ at hb
  push_cast at hb
  apply le_of_mul_le_mul_left _ (Real.log_pos one_lt_two)
  refine (hl.trans (mul_le_mul_of_nonneg_left hb zero_le_two)).trans_eq ?_
  rw [rate, mul_left_comm (Real.log 2), mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']
  ring

theorem bins_budget (n a m : ℕ) (h : near D P n) :
    ∑ j ∈ range n, (P j).avg (fun x y => bins a m (D.d j x y))
        ≤ budget a * rate μ := by
  unfold bins
  simp_rw [Pairing.sums _ _ (fun i x y => q (a+i) * hit (q (a+i+1)) (D.d _ x y))]
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (bin_budget a m) (rate_nn μ))
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  simp_rw [Pairing.scale]
  rw [← mul_sum,mul_assoc,Nat.cast_add]
  exact mul_le_mul_of_nonneg_left (by simpa only [Nat.cast_add] using tail_budget D P n (a+i) h)
    (q_pos _).le

end AffineOverlap
