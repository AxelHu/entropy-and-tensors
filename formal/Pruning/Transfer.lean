import Pruning.Lottery

/-! One step of pairwise mass transfer and its progress measure. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

open scoped Classical
variable {I : Type} [Fintype I]

noncomputable section

def fractional (p : I → ℝ) : Finset I := univ.filter (fun i => 0 < p i ∧ p i < 1)

def alive (p : I → ℝ) : Finset I := univ.filter (fun i => 0 < p i)

theorem terminal {p : I → ℝ} {K : ℕ} (hp : ∀ i, 0 ≤ p i)
    (hk : ∑ i, p i ≤ K) (h : #(fractional p) ≤ 1) : #(alive p) ≤ K := by
  classical
  let d := fun i => (if 0 < p i then (1:ℝ) else 0) - p i
  have hsum : ∑ i, d i = (#(alive p):ℝ) - ∑ i, p i := by
    simp only [d, alive, sum_sub_distrib, sum_boole]
  have hd (i : I) (hi : i ∉ fractional p) : d i ≤ 0 := by
    simp only [fractional, mem_filter, mem_univ, true_and] at hi
    dsimp [d]
    split_ifs with hpos
    · exact sub_nonpos.mpr (le_of_not_gt (fun hh => hi ⟨hpos,hh⟩))
    · exact sub_nonpos.mpr (hp i)
  have small : ∑ i, d i < 1 := by
    by_cases z : (fractional p).Nonempty
    · obtain ⟨j,hj⟩ := z
      rw [← add_sum_erase _ d (mem_univ j)]
      have hz : ∑ i ∈ univ.erase j, d i ≤ 0 := by
        apply sum_nonpos
        intro i hi
        exact hd _ fun ho => (not_lt.mpr h)
          (one_lt_card.mpr ⟨i,ho,j,hj,(mem_erase.mp hi).1⟩)
      have hj' := ((mem_filter.mp hj).2).1
      have hlt : d j < 1 := by simp [d,hj']
      linarith
    · refine lt_of_le_of_lt (sum_nonpos (fun i _ => hd _ (fun hi => z ⟨i,hi⟩))) zero_lt_one
  rw [hsum] at small
  by_contra hn
  have hv : (K:ℝ) + 1 ≤ #(alive p) := by exact_mod_cast Nat.succ_le_of_lt (not_le.mp hn)
  linarith

def slope (i j x : I) : ℝ := (if x = i then 1 else 0) - (if x = j then 1 else 0)

def gap (p : I → ℝ) (i j : I) := min (1-p i) (p j)

def move (p : I → ℝ) (i j x : I) := p x + gap p i j * slope i j x

omit [Fintype I] in
theorem slope_swap (i j x : I) : slope j i x = -slope i j x := by
  unfold slope
  ring

omit [Fintype I] in
theorem slope_mixed {i j x y : I} (h : x ≠ y) : slope i j x * slope i j y ≤ 0 := by
  unfold slope
  split_ifs <;> norm_num1 <;> grind

theorem move_step {p : I → ℝ} (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1)
    {i j : I} (hi : i ∈ fractional p) (hj : j ∈ fractional p) (hn : i ≠ j) :
    0 < gap p i j ∧ (∀ x, 0 ≤ move p i j x ∧ move p i j x ≤ 1) ∧
    (∑ x, move p i j x) = ∑ x, p x ∧ #(fractional (move p i j)) < #(fractional p) := by
  have ii := (mem_filter.mp hi).2
  have jj := (mem_filter.mp hj).2
  have g : 0 < gap p i j := lt_min (sub_pos.mpr ii.2) jj.1
  have li : gap p i j ≤ 1 - p i := min_le_left _ _
  have lj : gap p i j ≤ p j := min_le_right _ _
  have mi : move p i j i = p i + gap p i j := by simp [move,slope,hn]
  have mj : move p i j j = p j - gap p i j := by simp [move,slope,Ne.symm hn,sub_eq_add_neg]
  have other (x : I) (xi : x ≠ i) (xj : x ≠ j) : move p i j x = p x := by
    simp [move,slope,xi,xj]
  refine ⟨g,?_,?_,?_⟩
  · intro x
    by_cases xi : x = i
    · rw [xi, mi]; constructor <;> linarith [ii.1]
    by_cases xj : x = j
    · rw [xj, mj]; constructor <;> linarith [jj.2]
    rw [other x xi xj]
    exact hp x
  · simp only [move, sum_add_distrib, ← mul_sum, slope, sum_sub_distrib,
      sum_ite_eq', mem_univ, if_true, sub_self, mul_zero, add_zero]
  · apply card_lt_card
    constructor
    · intro x hx
      by_cases xi : x = i
      · rwa [xi]
      by_cases xj : x = j
      · rwa [xj]
      simpa only [fractional, mem_filter, other x xi xj] using hx
    · intro h
      have h1 := (mem_filter.mp (h hi)).2
      have h2 := (mem_filter.mp (h hj)).2
      rw [mi] at h1
      rw [mj] at h2
      rcases le_total (1-p i) (p j) with ha | ha
      · have hq : gap p i j = 1-p i := min_eq_left ha
        linarith [h1.2]
      · have hq : gap p i j = p j := min_eq_right ha
        linarith [h2.1]
end

end Pruning
