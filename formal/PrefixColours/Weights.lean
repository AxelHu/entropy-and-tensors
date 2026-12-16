import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite pricing certificate. Weighted prefixes have no hidden asymptotic remainder. -/
open Finset
namespace PrefixColours
set_option maxHeartbeats 1200000

noncomputable section

def g (i : ℕ) : ℝ := 1 / ((i : ℝ) * (i + 1))

lemma g_pos {i : ℕ} (hi : 0 < i) : 0 < g i := by unfold g; positivity
lemma g_anti {i j : ℕ} (hi : 0 < i) (h : i ≤ j) : g j ≤ g i := by
  have hh : (i : ℝ) ≤ j := by exact_mod_cast h
  unfold g
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul hh (add_le_add_left hh _) (by positivity) (by positivity))

lemma total_g {i j : ℕ} (hi : 1 ≤ i) (h : i ≤ j) :
    ∑ k ∈ Ico i j, g k = 1 / (i : ℝ) - 1 / (j : ℝ) := by
  have he := sum_Ico_sub (fun x : ℕ => -1 / (x : ℝ)) h
  calc
    _ = ∑ k ∈ Ico i j, ((-1 : ℝ) / (↑(k + 1 : ℕ)) - -1 / (k : ℝ)) := by
      apply sum_congr rfl
      intro k hk
      have hk' : 0 < k := hi.trans (mem_Ico.mp hk).1
      unfold g
      rw [Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    _ = _ := by rw [he]; ring

def weight (i j : ℕ) := g j + min (g i) (2 * g j)

lemma weight_sum {j : ℕ} (hj : 0 < j) : ∃ m : ℕ, 0 < m ∧
    ∑ i ∈ Ico 1 j, weight i j = 2 * ((m : ℝ) - 2) * g j + 1 / (m : ℝ) := by
  let S := (Icc 1 j).filter fun i => g i < 2 * g j
  have hs : S.Nonempty := ⟨j,mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,le_rfl⟩,by linarith [g_pos hj]⟩⟩
  let m := S.min' hs
  obtain ⟨hmem,hg⟩ := mem_filter.mp (S.min'_mem hs)
  obtain ⟨hm,hj'⟩ : 1 ≤ m ∧ m ≤ j := mem_Icc.mp hmem
  refine ⟨m,hm,?_⟩
  have hleft : ∑ i ∈ Ico 1 m, min (g i) (2 * g j) = ((m:ℝ) - 1) * (2 * g j) := by
    rw [sum_eq_card_nsmul (b := 2 * g j) ?_, nsmul_eq_mul,Nat.card_Ico,
      Nat.cast_sub hm,Nat.cast_one]
    intro i hi
    apply min_eq_right
    by_contra! h
    have hh : m ≤ i := S.min'_le _ (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.le.trans hj'⟩,h⟩)
    exact (not_lt.mpr hh) (mem_Ico.mp hi).2
  have hright : ∑ i ∈ Ico m j, min (g i) (2 * g j) = 1 / (m:ℝ) - 1 / (j:ℝ) := by
    rw [← total_g hm hj']
    exact sum_congr rfl fun i hi => min_eq_left ((g_anti hm (mem_Ico.mp hi).1).trans hg.le)
  unfold weight
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub hj,Nat.cast_one,
    ← sum_Ico_consecutive (fun i => min (g i) (2 * g j)) hm hj',hleft,hright]
  have hc : ((j:ℝ) + 1) * g j = 1 / (j:ℝ) := by unfold g; field_simp
  linarith

lemma row_price {j : ℕ} (hj : 0 < j) :
    2 * Real.sqrt 2 * (1 / ((j:ℝ) + 1)) - 4 * g j ≤ ∑ i ∈ Ico 1 j, weight i j := by
  obtain ⟨m,hm,he⟩ := weight_sum hj
  have hg : 1 / ((j:ℝ) + 1) ^ 2 ≤ g j := by
    unfold g
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith [(show (0:ℝ) ≤ j by positivity)]
  have h : 2 * Real.sqrt 2 * (1 / ((j:ℝ) + 1)) ≤
      2 * m * (1 / ((j:ℝ) + 1) ^ 2) + 1 / (m:ℝ) := by
    field_simp
    nlinarith [sq_nonneg (Real.sqrt 2 * m - ((j:ℝ)+1)),
      congrArg (fun x : ℝ => x * (m:ℝ)^2) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]
  rw [he]
  linarith [mul_le_mul_of_nonneg_left hg (show (0:ℝ) ≤ 2 * (m:ℝ) by positivity)]
end

end PrefixColours
