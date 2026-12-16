import PrefixColours.Prices

/-! Weights on both orientations. This removes any need to assume symmetry in the lower bound. -/
open Finset
namespace PrefixColours
set_option maxHeartbeats 1200000

noncomputable section

def pts (N : ℕ) := Ico 1 (N+1)
def square (N : ℕ) := ((pts N) ×ˢ (pts N)).filter fun e => e.1 ≠ e.2
def tri (i j : ℕ) : ℝ := if i < j then weight i j else 0
def value (e : ℕ × ℕ) : ℝ := tri e.1 e.2 + tri e.2 e.1

lemma square_mem {N : ℕ} {e : ℕ × ℕ} :
    e ∈ square N ↔ e.1 ∈ pts N ∧ e.2 ∈ pts N ∧ e.1 ≠ e.2 := by
  simp only [square,mem_filter,mem_product,and_assoc]

lemma square_mono : Monotone square := by
  intro n m h e he
  obtain ⟨hi,hj,hne⟩ := square_mem.mp he
  rw [square_mem]
  unfold pts at *
  simp only [mem_Ico] at *
  exact ⟨⟨hi.1, by omega⟩,⟨hj.1,by omega⟩,hne⟩

lemma tri_sum {N j : ℕ} (hj : j ∈ pts N) :
    ∑ i ∈ pts N, tri i j = ∑ i ∈ Ico 1 j, weight i j := by
  have h : (pts N).filter (fun i => i < j) = Ico 1 j := by
    ext i
    have hh := mem_Ico.mp hj
    simp only [pts,mem_filter,mem_Ico]
    omega
  unfold tri
  rw [← sum_filter,h]

lemma value_eq (N : ℕ) :
    ∑ e ∈ square N, value e = 2 * ∑ j ∈ pts N, ∑ i ∈ Ico 1 j, weight i j := by
  have hs : ∑ e ∈ square N, value e = ∑ e ∈ pts N ×ˢ pts N, value e := by
    rw [square,sum_filter]
    apply sum_congr rfl
    intro e _
    by_cases h : e.1 = e.2
    · simp [value,tri,h]
    · simp only [if_pos h]
  rw [hs,sum_product]
  change ∑ i ∈ pts N, ∑ j ∈ pts N, (tri i j + tri j i) = _
  simp only [sum_add_distrib]
  rw [sum_comm (f := tri),←two_mul]
  exact congrArg (fun x : ℝ => 2*x) (sum_congr rfl fun _ hj => tri_sum hj)

def harmonic (N : ℕ) := ∑ j ∈ pts N, 1 / ((j:ℝ) + 1)

lemma pts_g (N : ℕ) : ∑ j ∈ pts N, g j ≤ 1 := by
  unfold pts
  rw [total_g le_rfl (by omega),Nat.cast_one,div_one]
  exact sub_le_self _ (by positivity)

lemma value_total (N : ℕ) :
    4 * Real.sqrt 2 * harmonic N - 8 ≤ ∑ e ∈ square N, value e := by
  have hh := sum_le_sum (s := pts N) fun j hj => row_price (mem_Ico.mp hj).1
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at hh
  rw [value_eq]
  unfold harmonic
  linarith [pts_g N]

lemma price_pair {t : ℕ} {e : ℕ × ℕ} (ht : 0 < t) (he : e.1 ≠ e.2)
    (hm : t ≤ max e.1 e.2) : value e ≤ price t e.1 + price t e.2 := by
  rcases lt_or_gt_of_ne he with h|h
  · rw [max_eq_right h.le] at hm
    rw [value,tri,tri,if_pos h,if_neg (not_lt.mpr h.le),add_zero]
    exact cover ht hm
  · rw [max_eq_left h.le] at hm
    rw [value,tri,tri,if_pos h,if_neg (not_lt.mpr h.le),zero_add,add_comm (price t e.1)]
    exact cover ht hm
end

end PrefixColours
