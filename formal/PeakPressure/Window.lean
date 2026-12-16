import PeakPressure.ShearBill

/-! An increasing clock spends only bounded weight in a fixed overshoot window. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

def reserve (n U l x : ℝ) := max 0 (min (n+U+l-x) (U+l))

theorem reserve_anti (n U l : ℝ) : Antitone (reserve n U l) := by
  intro x y h
  exact max_le_max le_rfl (min_le_min (by linarith) le_rfl)

def token (n U x : ℝ) := if n ≤ x ∧ x ≤ n+U then (1:ℝ) else 0

theorem token_nn (n U x : ℝ) : 0 ≤ token n U x := by unfold token;split <;> norm_num

theorem spent {l : ℝ} (hl : 0 < l) (n U x : ℝ) :
    l*token n U x + reserve n U l (x+l) ≤ reserve n U l x := by
  unfold token
  split
  · rename_i h
    unfold reserve
    rw [min_eq_left (by linarith : n+U+l-(x+l) ≤ U+l),
      min_eq_left (by linarith : n+U+l-x ≤ U+l),max_eq_right (by linarith : 0 ≤ n+U+l-(x+l)),
      max_eq_right (by linarith : 0 ≤ n+U+l-x)]
    linarith
  · rw [mul_zero,zero_add]
    exact reserve_anti _ _ _ (by linarith)

variable [Fintype ι] [DecidableEq ι] {P : ι → ℝ} {l U : ℝ}

theorem expenditure (hp : ∑ i, dy (-P i) ≤ 1) (hl : 0 < l)
    (n U : ℝ) (k : ℕ) (f : List ι → ℝ)
    (hf : ∀ w i, f w+l ≤ f (w++[i])) :
    l*(∑ w ∈ words ι k, dy (-total P w) * token n U (f w)) ≤ reserve n U l (f []) := by
  induction k generalizing f with
  | zero =>
    simp only [words,sum_singleton,total,neg_zero,dy_zero,one_mul]
    exact (le_add_of_nonneg_right (le_max_left 0 _)).trans (spent hl n U (f []))
  | succ k ih =>
    rw [sum_words,mul_add]
    simp only [total,neg_zero,dy_zero,one_mul,neg_add,dy_add,mul_assoc,← mul_sum]
    refine le_trans (add_le_add le_rfl ?_) (spent hl n U (f []))
    rw [mul_sum]
    have h : 0 ≤ reserve n U l (f []+l) := le_max_left _ _
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right hp h).trans (by rw [one_mul]))
    rw [sum_mul]
    refine sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (dy_pos _).le
    refine (ih (fun w => f (i::w)) ?_).trans (reserve_anti _ _ _ (hf [] i))
    exact fun w j => hf (i::w) j

theorem window (hp : ∑ i, dy (-P i) ≤ 1) (hl : 0 < l) (hU : 0 ≤ U)
    (n : ℝ) (k : ℕ) (f : List ι → ℝ)
    (hf : ∀ w i, f w+l ≤ f (w++[i])) :
    (∑ w ∈ words ι k, dy (-total P w) * token n U (f w)) ≤ (U+l)/l := by
  rw [le_div_iff₀ hl, mul_comm]
  exact (expenditure hp hl n U k f hf).trans
    (max_le (by linarith) (min_le_right _ _))

theorem mass_geometric (hp : ∑ i, dy (-P i) < 1) (k : ℕ) :
    ∑ w ∈ words ι k, dy (-total P w) ≤ 1/(1-∑ i, dy (-P i)) := by
  generalize hn : ∑ i, dy (-P i) = x at *
  have h : 1/(1-x)*(1-x) = 1 := div_mul_cancel₀ _ (sub_pos.mpr hp).ne'
  induction k with
  | zero =>
    simp only [words,sum_singleton,total,neg_zero,dy_zero]
    have he : 0 ≤ x := hn ▸ sum_nonneg (fun i _ => (dy_pos _).le)
    rw [le_div_iff₀ (by linarith : 0 < 1-x)]
    linarith
  | succ k ih =>
    rw [sum_words]
    simp only [total, neg_add, dy_add, neg_zero, dy_zero, ← mul_sum, ← sum_mul, hn]
    have he : 0 ≤ x := hn ▸ sum_nonneg (fun i _ => (dy_pos _).le)
    linarith [mul_le_mul_of_nonneg_left ih he]

end PeakPressure
