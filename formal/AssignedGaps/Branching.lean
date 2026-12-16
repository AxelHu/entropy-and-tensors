import AssignedGaps.Schedule
import AssignedGaps.Steering

/-! Balancing the logarithmic branch count under an interval budget of forced levels. -/
open Finset
namespace AssignedGaps
set_option maxHeartbeats 1200000

noncomputable section

/-- One unit separates the two branching exponents. On a forced level
    we take the lower one. Otherwise we increase exactly when behind. -/
theorem balance {δ β C : ℝ} {f D : ℕ → ℝ} (hδ : 0 ≤ δ) (hβ : β ≤ δ)
    (hu : δ ≤ 1) (hc : 0 ≤ C) (h₀ : D 0 = 0)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ 1)
    (budget : ∀ a b, a ≤ b → ∑ i ∈ Ico a b, f i ≤ β*((b:ℝ)-a)+C)
    (h : ∀ i, D (i+1) = D i + δ - if D i < 0 then f i else 1) :
    ∀ n : ℕ, -(C+1) ≤ D n ∧ D n ≤ 1 := by
  have aux : ∀ n : ℕ, D n ≤ 1 ∧ (0 ≤ D n ∨
      ∃ m ≤ n, D n ≥ -1+δ*((n:ℝ)-m) - ∑ i ∈ Ico m n, f i) := by
    intro n
    induction n with
    | zero => simp [h₀]
    | succ n ih =>
      rw [h]
      by_cases hn : D n < 0
      · rw [if_pos hn]
        refine ⟨by linarith [(hf n).1],.inr ?_⟩
        obtain ⟨m,hm,hb⟩ := ih.2.resolve_left (not_le_of_gt hn)
        refine ⟨m,by omega,?_⟩
        rw [sum_Ico_succ_top hm,Nat.cast_succ];linarith
      · rw [if_neg hn]
        exact ⟨by linarith [ih.1],.inr ⟨n+1,le_rfl,by simp; linarith⟩⟩
  intro n
  obtain ⟨he,hh⟩ := aux n
  refine ⟨?_,he⟩
  rcases hh with h|⟨m,hm,hb⟩
  · linarith
  · have hmn : 0 ≤ (n:ℝ)-m := sub_nonneg.mpr (by exact_mod_cast hm)
    linarith [mul_le_mul_of_nonneg_right hβ hmn, budget m n hm]

/-- The control window of an output slot meets only its shifted slot
    and the immediately preceding one. -/
theorem controls_disjoint {L d e u v : ℤ} (hL : 0 < L)
    (h : 2 ≤ |(u-d/L)-(v-e/L)|) :
    Disjoint (Ico (L*u-d) (L*u-d+L)) (Ico (L*v-e) (L*v-e+L)) := by
  have hd := Int.emod_add_mul_ediv d L
  have he := Int.emod_add_mul_ediv e L
  have hd₁ := Int.emod_nonneg d hL.ne'
  have he₁ := Int.emod_nonneg e hL.ne'
  have hd₂ := Int.emod_lt_of_pos d hL
  have he₂ := Int.emod_lt_of_pos e hL
  rw [disjoint_left]
  intro t ht hx
  obtain ⟨a,b⟩ := mem_Ico.mp ht
  obtain ⟨c,f⟩ := mem_Ico.mp hx
  apply (not_lt_of_ge h)
  rw [abs_lt]
  constructor
  · apply (mul_lt_mul_iff_right₀ hL).mp;linarith
  · apply (mul_lt_mul_iff_right₀ hL).mp;linarith
end

end AssignedGaps
