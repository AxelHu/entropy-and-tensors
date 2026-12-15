import DiagonalOverlap.Choice

/-! Joint inclusion probabilities for overlapping and disjoint candidates. -/
noncomputable section
namespace DiagonalOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

variable {m n : ℕ} [NeZero n] (i j : Candidate m n)

/-- Overlapping but different candidate blocks cannot both be selected. -/
lemma takeAge_exclusive (h : i ≠ j) (hij : ¬later i j) (hji : ¬later j i) :
    mean (pickLaw m n) (fun s => takeAge i s * takeAge j s) = 0 := by
  have hz : (fun s => takeAge i s * takeAge j s) = (fun _ => (0 : ℝ)) := by
    funext s
    by_cases hi : takeAge i s = 0
    · rw [hi,zero_mul]
    by_cases hj : takeAge j s = 0
    · rw [hj,mul_zero]
    exact ((disjoint_choices i j s h hi hj).elim hij hji).elim
  rw [hz, mean_const]

lemma takeAge_diag :
    mean (pickLaw m n) (fun s => takeAge i s * takeAge i s) = (2 * (n : ℝ))⁻¹ := by
  rw [← takeAge_mean i]
  congr 1
  funext s
  rcases takeAge_values i s with h|h <;> simp [h]

lemma takeAge_pair (hne : i ≠ j) :
    mean (pickLaw m n) (fun s => takeAge i s * takeAge j s) ≤ ((n : ℝ)⁻¹)^2 := by
  by_cases he : i.1 = j.1
  · have hn : age i + n > age j ∧ age j + n > age i := by
      unfold age
      rw [he]
      omega
    rw [takeAge_exclusive i j hne (not_le.mpr hn.1) (not_le.mpr hn.2)]
    exact sq_nonneg _
  let F (z : Fin m → Fin n) := hit i.2 (z i.1) * hit j.2 (z j.1)
  calc
    _ ≤ mean (pickLaw m n) fun s => F s.2 := by
      refine mean_mono _ fun s => ?_
      rcases hit_values (parity i) s.1 with a|a <;>
        rcases hit_values (parity j) s.1 with b|b <;>
        rcases hit_values i.2 (s.2 i.1) with c|c <;>
        rcases hit_values j.2 (s.2 j.1) with d|d <;> simp [takeAge,F,a,b,c,d]
    _ = ((n : ℝ)⁻¹)^2 := by
      unfold pickLaw
      rw [mean_indep _ _ (fun _ : Fin 2 => F), mean_const]
      simpa only [Fintype.card_fin] using iid_two_hits i.1 j.1 he i.2 j.2

end DiagonalOverlap
