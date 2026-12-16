import PeakPressure.Window

/-! Two decreasing weights compete, so take the smaller of the two summed tails. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

variable [Fintype ι]

def tailBill (P : ι → ℝ) (k : ℕ) : ℝ :=
  let p := ∑ i, dy (-P i)
  if p < 1 then 1/(1-p) else (k:ℝ)+1

variable [DecidableEq ι] {P Q : ι → ℝ} {l U : ℝ}

theorem tail_bound (hp : ∑ i, dy (-P i) ≤ 1) (k : ℕ) :
    ∑ w ∈ words ι k, dy (-total P w) ≤ tailBill P k := by
  unfold tailBill
  dsimp only
  split
  · rename_i h
    exact mass_geometric h k
  · exact mass hp k

theorem double_window (hp : ∑ i, dy (-P i) ≤ 1) (hq : ∑ i, dy (-Q i) ≤ 1)
    (hl : 0 < l) (hU : 0 ≤ U)
    (n : ℝ) (k : ℕ) (f : List ι → List ι → ℝ)
    (hf : ∀ v w i, f v w+l ≤ f v (w++[i])) :
    (∑ v ∈ words ι k, ∑ z ∈ words ι k,
      dy (-total P v-total Q z) * token n U (f v z)) ≤ tailBill P k * ((U+l)/l) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (tail_bound hp k) (by positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro v _
  have h := window hq hl hU n k (f v) (hf v)
  simp only [sub_eq_add_neg,dy_add,mul_assoc,← mul_sum]
  exact mul_le_mul_of_nonneg_left h (dy_pos _).le

theorem every_cut (hp : ∑ i, dy (-P i) ≤ 1) (hq : ∑ i, dy (-Q i) ≤ 1)
    (hl : 0 < l) (hU : 0 ≤ U)
    (n : ℝ) (k : ℕ) (f : List ι → ℝ)
    (hf : ∀ w i, f w+l ≤ f (w++[i]))
    (hg : ∀ w z i, f (w++z)+l ≤ f ((w++[i])++z)) :
    (∑ w ∈ words ι k,
      cuts (fun v z => dy (-total P v-total Q z)) w * token n U (f w)) ≤
      min (tailBill P k) (tailBill Q k) * ((U+l)/l) := by
  let g := fun v z => dy (-total P v-total Q z) * token n U (f (v++z))
  have h₀ : ∀ v z, 0 ≤ g v z := fun v z => mul_nonneg (dy_pos _).le (token_nn _ _ _)
  refine le_trans (le_of_eq ?_) ((cuts_sum h₀ k).trans ?_)
  · apply sum_congr rfl
    intro w _
    rw [mul_comm,cuts_mul]
    exact cuts_eq fun v z e => by rw [e];exact mul_comm _ _
  rcases le_total (tailBill P k) (tailBill Q k) with ht|ht
  · rw [min_eq_left ht]
    exact double_window hp hq hl hU n k (fun v z => f (v++z))
      (fun v z i => by simpa using hf (v++z) i)
  rw [min_eq_right ht,sum_comm]
  refine le_trans (le_of_eq ?_) (double_window hq hp hl hU n k (fun v z => f (z++v))
    (fun v z i => hg z v i))
  refine sum_congr rfl fun v _ => sum_congr rfl fun z _ => ?_
  unfold g
  rw [show -total P z - total Q v = -total Q v - total P z by ring]

end PeakPressure
