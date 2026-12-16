import PeakPressure.Clocks

/-! Counting all two-part words by multiplying two subprobability masses. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

section
variable [Fintype ι] [DecidableEq ι]

def words (ι : Type*) [Fintype ι] [DecidableEq ι] : ℕ → Finset (List ι)
| 0 => {[]}
| n+1 => insert [] (univ.biUnion fun i : ι => (words ι n).image (List.cons i))

@[simp] theorem mem_words {n : ℕ} {w : List ι} :
    w ∈ words ι n ↔ w.length ≤ n := by
  induction n generalizing w with
  | zero => simp [words]
  | succ n ih =>
    cases w with
    | nil => simp [words]
    | cons i w => simp [words, ih]

theorem sum_words (f : List ι → ℝ) (n : ℕ) :
    (∑ w ∈ words ι (n+1), f w) =
      f [] + ∑ i : ι, ∑ w ∈ words ι n, f (i::w) := by
  rw [words, sum_insert (by simp), sum_biUnion]
  · congr 1
    exact sum_congr rfl fun i _ => sum_image (by
      intro v _ w _ hvw
      simpa using hvw)
  · intro i _ j _ hij
    refine disjoint_left.mpr ?_
    intro w h1 h2
    obtain ⟨v, _, rfl⟩ := mem_image.mp h1
    obtain ⟨u, _, hu⟩ := mem_image.mp h2
    exact hij (List.cons.inj hu).1.symm

theorem mass {P : ι → ℝ} (hp : ∑ i, dy (-P i) ≤ 1) (n : ℕ) :
    ∑ w ∈ words ι n, dy (-total P w) ≤ (n:ℝ) + 1 := by
  induction n with
  | zero => simp [words,total]
  | succ n ih =>
    rw [sum_words]
    simp only [total, neg_add, dy_add, neg_zero, dy_zero, ← mul_sum, ← sum_mul, Nat.cast_succ]
    have h := mul_le_mul hp ih (sum_nonneg fun i _ => (dy_pos _).le) zero_le_one
    linarith

theorem mass_pair {P Q : ι → ℝ} (hp : ∑ i, dy (-P i) ≤ 1)
    (hq : ∑ i, dy (-Q i) ≤ 1) (n : ℕ) :
    ∑ w ∈ (words ι n) ×ˢ (words ι n),
      dy (-total P w.1 - total Q w.2) ≤ ((n:ℝ) + 1)^2 := by
  simp only [sum_product, sub_eq_add_neg, dy_add, ← mul_sum, ← sum_mul, sq]
  exact mul_le_mul (mass hp n) (mass hq n)
    (sum_nonneg fun _ _ => (dy_pos _).le) (by positivity)
end

end PeakPressure
