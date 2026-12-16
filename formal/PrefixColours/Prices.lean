import PrefixColours.Weights

/-! Endpoint prices for a colour born at time t. The middle range absorbs the near pairs. -/
open Finset
namespace PrefixColours
set_option maxHeartbeats 1200000

noncomputable section

def fee (t : ℕ) : ℝ := 1 / (2 * (t:ℝ)^2)
def price (t i : ℕ) : ℝ :=
  if i < t then fee t else if i < 2*t then 3 * g i - fee t else g i

lemma fee_pos {t : ℕ} (ht : 0 < t) : 0 < fee t := by unfold fee; positivity

lemma late {i t : ℕ} (ht : 0 < t) (hi : t ≤ i) :
    g i ≤ price t i ∧ 3 * g i - fee t ≤ price t i := by
  have hi' := ht.trans_le hi
  unfold price
  rw [if_neg (not_lt.mpr hi)]
  by_cases h : i < 2*t
  · rw [if_pos h]
    have hp : (i:ℝ)+1 ≤ 2*t := by exact_mod_cast h
    have hh : fee t ≤ 2 * g i := by
      unfold fee g
      field_simp
      nlinarith [(show 0 ≤ (i:ℝ) by positivity)]
    exact ⟨by linarith,le_rfl⟩
  · rw [if_neg h]
    have hp : 2*(t:ℝ) ≤ i := by exact_mod_cast not_lt.mp h
    have hh : 2 * g i ≤ fee t := by
      unfold fee g
      field_simp
      nlinarith [(show 0 ≤ (i:ℝ) by positivity), (show 0 ≤ (t:ℝ) by positivity)]
    exact ⟨le_rfl,by linarith⟩

lemma price_pos {i t : ℕ} (ht : 0 < t) : 0 < price t i := by
  by_cases h : i < t
  · simp only [price,if_pos h]; exact fee_pos ht
  · have hi := not_lt.mp h
    exact (g_pos (ht.trans_le hi)).trans_le (late ht hi).1

lemma cover {i j t : ℕ} (ht : 0 < t) (hj : t ≤ j) :
    weight i j ≤ price t i + price t j := by
  unfold weight
  by_cases hi : i < t
  · have hh : price t i = fee t := if_pos hi
    linarith [(late ht hj).2, min_le_right (g i) (2 * g j)]
  · linarith [(late ht hj).1,(late ht (not_lt.mp hi)).1,min_le_left (g i) (2 * g j)]

lemma price_total {t : ℕ} (ht : 0 < t) (N : ℕ) :
    ∑ i ∈ Ico 1 (N+1), price t i ≤ 2 * (1/(t:ℝ)) := by
  let R := N+1+2*t
  have hR : 2*t ≤ R := by omega
  have ha : ∑ i ∈ Ico 1 t, price t i = ((t:ℝ)-1) * fee t := by
    rw [sum_eq_card_nsmul (b := fee t) ?_,nsmul_eq_mul,Nat.card_Ico,Nat.cast_sub ht,
      Nat.cast_one]
    exact fun i hi => if_pos (mem_Ico.mp hi).2
  have hb : ∑ i ∈ Ico t (2*t), price t i =
      3 * (1 / (t:ℝ) - 1 / (2*t:ℝ)) - t * fee t := by
    calc
      _ = ∑ i ∈ Ico t (2*t), (3 * g i - fee t) := by
        apply sum_congr rfl
        intro i hi
        exact (if_neg (not_lt.mpr (mem_Ico.mp hi).1)).trans (if_pos (mem_Ico.mp hi).2)
      _ = _ := by
        rw [sum_sub_distrib,← mul_sum,total_g ht (by omega),sum_const,nsmul_eq_mul,
          Nat.card_Ico,show 2*t-t = t by omega,Nat.cast_mul,Nat.cast_ofNat]
  have hc : ∑ i ∈ Ico (2*t) R, price t i = 1 / (2*t:ℝ) - 1 / (R:ℝ) := by
    calc
      _ = ∑ i ∈ Ico (2*t) R, g i := by
        apply sum_congr rfl
        intro i hi
        have hh := (mem_Ico.mp hi).1
        unfold price
        rw [if_neg (by omega),if_neg (by omega)]
      _ = _ := by rw [total_g (by omega) hR,Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ ∑ i ∈ Ico 1 R, price t i := by
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => (price_pos ht).le)
      intro i hi
      exact mem_Ico.mpr ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.trans_le (by unfold R; omega)⟩
    _ ≤ _ := by
      rw [← sum_Ico_consecutive _ (show 1 ≤ 2*t by omega) hR,
        ← sum_Ico_consecutive _ ht (show t ≤ 2*t by omega),ha,hb,hc]
      have hr : 1/(2*t:ℝ) = (1/(t:ℝ))/2 := by field_simp
      rw [hr]
      linarith [fee_pos ht, (show 0 ≤ 1/(R:ℝ) by positivity)]
end

end PrefixColours
