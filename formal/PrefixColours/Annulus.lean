import PrefixColours.Budget

/-! The weighted bound on any finite annulus, paying the individual costs of holes. -/
open Finset
namespace PrefixColours
set_option maxHeartbeats 1200000

noncomputable section

def shell (m N : ℕ) := square N \ square m
def toll (m N : ℕ) := ∑ j ∈ Ico (m+1) (N+1), 1 / ((j:ℝ) + 1)

lemma shell_weight {m N : ℕ} (h : m ≤ N) :
    4 * Real.sqrt 2 * toll m N - 8 * (1 / ((m:ℝ)+1)) ≤ ∑ e ∈ shell m N, value e := by
  have hs := sum_Ico_consecutive (fun j => ∑ i ∈ Ico 1 j, weight i j)
    (show 1 ≤ m+1 by omega) (show m+1 ≤ N+1 by omega)
  have hh := sum_le_sum (s := Ico (m+1) (N+1)) fun j hj => row_price
    (show 0 < j by have := (mem_Ico.mp hj).1; omega)
  rw [sum_sub_distrib,← mul_sum,← mul_sum,total_g (by omega) (by omega),
    Nat.cast_add,Nat.cast_one] at hh
  rw [shell,sum_sdiff_eq_sub (square_mono h),value_eq,value_eq]
  unfold pts toll
  linarith [(show (0:ℝ) ≤ 1 / (↑(N+1:ℕ) : ℝ) by positivity)]

lemma shell_cost {m N : ℕ} {e : ℕ × ℕ} (h : e ∈ shell m N) :
    value e ≤ 3 * g (m+1) := by
  obtain ⟨he,hn⟩ := mem_sdiff.mp h
  obtain ⟨hi,hj,hne⟩ := square_mem.mp he
  rw [square_mem] at hn
  simp only [pts,mem_Ico] at hi hj hn
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · rw [value,tri,tri,if_pos hlt,if_neg (not_lt.mpr hlt.le),add_zero,weight]
    linarith [min_le_right (g e.1) (2*g e.2),g_anti (Nat.succ_pos m)
      (show m+1 ≤ e.2 by omega)]
  · rw [value,tri,tri,if_pos hlt,if_neg (not_lt.mpr hlt.le),zero_add,weight]
    linarith [min_le_right (g e.2) (2*g e.1),g_anti (Nat.succ_pos m)
      (show m+1 ≤ e.1 by omega)]

lemma holes {m N : ℕ} {S : Finset (ℕ × ℕ)} (h : m ≤ N) (hs : S ⊆ shell m N) :
    4 * Real.sqrt 2 * toll m N - 8 * (1 / ((m:ℝ)+1)) ≤
      (∑ e ∈ S, value e) + (shell m N \ S).card * (3 * g (m+1)) := by
  have hh := sum_le_card_nsmul (shell m N \ S) value (3*g (m+1))
    (fun _ he => shell_cost (mem_sdiff.mp he).1)
  rw [nsmul_eq_mul] at hh
  linarith [shell_weight h,sum_sdiff (f := value) hs]

variable {α : Type*} [DecidableEq α] {C : ℕ × ℕ → α}

theorem annular_bound {m N : ℕ} {r : ℝ} {S : Finset (ℕ × ℕ)}
    (h : m < N) (hr : 0 ≤ r) (hs : S ⊆ shell m N) (hp : properOn S C)
    (hc : ∀ n ∈ Ico (m+1) (N+1), ((marked S C n).card:ℝ) ≤ r*n) :
    (Real.sqrt 2 - r) * toll m N ≤ r + 2 / ((m:ℝ)+1)
      + (3/4:ℝ) * (shell m N \ S).card * g (m+1) := by
  have hn : S ⊆ square N := hs.trans sdiff_subset
  have ha := partial_budget hp N
  rw [inter_eq_right.mpr hn] at ha
  have hu : (marked S C N).card * (1 / ((N:ℝ)+1)) ≤ r := by
    rw [←mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    linarith [hc N (mem_Ico.mpr ⟨h,by omega⟩)]
  have hv : ∑ n ∈ pts N, (marked S C n).card * g n ≤ r * toll m N := by
    unfold pts toll
    rw [← sum_Ico_consecutive _ (show 1 ≤ m+1 by omega) (show m+1 ≤ N+1 by omega),
      mul_sum]
    have hz : ∑ n ∈ Ico 1 (m+1), (marked S C n).card * g n = 0 := by
      apply sum_eq_zero
      intro n hmn
      have hh : square n ∩ S = ∅ := by
        apply eq_empty_of_forall_notMem
        intro e he
        obtain ⟨he₁,he₂⟩ := mem_inter.mp he
        exact (mem_sdiff.mp (hs he₂)).2
          (square_mono (Nat.lt_succ_iff.mp (mem_Ico.mp hmn).2) he₁)
      simp only [marked,hh,image_empty,card_empty,Nat.cast_zero,zero_mul]
    rw [hz,zero_add]
    refine sum_le_sum fun n hn' => ?_
    have hn₀ : 0 < n := lt_of_lt_of_le (Nat.succ_pos m) (mem_Ico.mp hn').1
    have hh : (n:ℝ) * g n = 1/((n:ℝ)+1) := by unfold g; field_simp
    rw [←hh,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (hc n hn') (g_pos hn₀).le
  rw [show (2:ℝ) / ((m:ℝ)+1) = 2 * (1/((m:ℝ)+1)) by ring]
  linarith [holes h.le hs]
end

end PrefixColours
