import AssignedGaps.Join
import Mathlib.Analysis.SpecificLimits.Normed

/-! The two-clock theorem with arbitrary integer delays and countably many exact real rates. -/
open Finset
namespace AssignedGaps
set_option maxHeartbeats 1200000

noncomputable section
open Filter

theorem amount_cut (r : ℕ → ℝ) (J n : ℕ) :
    (∑ i ∈ range n, cut r J i) = ∑ i ∈ Ico J n, r i := by
  unfold cut
  have hh : (range n).filter (fun x => ¬ x < J) = Ico J n := by
    ext i;simp only [mem_filter,mem_range,mem_Ico];omega
  rw [← hh,sum_filter];apply sum_congr rfl;intro i _;by_cases h:i<J <;> simp [h]

theorem two_clocks {r : ℕ → ℝ} {β : ℝ} (hr : ∀ i, 0 ≤ r i)
    (hs : Summable r) (hl : (∑' i,r i) < β) (hu : β ≤ 1) :
    ∃ (C : ℝ) (K : ℕ → ℝ), ∀ q : ℕ → ℤ, ∃ S : ℕ → Times,
       Separated S q ∧ quota r β C S K := by
  let b := ∑' i,r i
  have hpos : 0 < β-b := by exact sub_pos.mpr hl
  obtain ⟨R,hR'⟩ := exists_int_gt (max 4 (4/(β-b)))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hR'
  have hR : 4 < R := by exact_mod_cast h₁
  have hp : 0 < (R:ℝ) := by linarith
  have hh := (div_lt_iff₀ hpos).mp h₂
  have le (n : ℕ) : ∑ i ∈ range n,r i ≤ b :=
    hs.sum_le_tsum (range n) (fun i _ => hr i)
  have he : b-1/(20*R) < b := sub_lt_self _ (by positivity)
  obtain ⟨J,hJ⟩ := (Tendsto.eventually_const_lt he hs.hasSum.tendsto_sum_nat).exists
  apply combine (J:=J) hr hR
  · linarith [mul_le_mul_of_nonneg_right (le J) hp.le, mul_le_mul_of_nonneg_right hu hp.le]
  · rw [← le_sub_iff_add_le',div_le_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_right (le J) hp.le]
  intro n
  rw [amount_cut]
  rcases le_total n J with h|h
  · simp [Ico_eq_empty_of_le h]
  · apply (le_div_iff₀ (by positivity : 0 < 20*(R:ℝ))).mp
    change b-1/(20*R) < ∑ i ∈ range J,r i at hJ
    linarith [Finset.sum_range_add_sum_Ico r h,le n]
end

end AssignedGaps
