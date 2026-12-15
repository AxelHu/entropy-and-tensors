import DiagonalOverlap.Expand

/-! Separate the diagonal and the two orientations of a disjoint pair. -/
noncomputable section
namespace DiagonalOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

variable {Ω : Type*} [Fintype Ω] {m n : ℕ} [NeZero n]
  (μ : Law Ω) (Z : Candidate m n → Ω → ℝ)

private def side (i j : Candidate m n) : ℝ :=
  if later i j then ((n : ℝ)⁻¹)^2 * mean μ (fun w => Z i w * Z j w) else 0

omit [NeZero n] in
private lemma side_nn (hz : ∀ j w, 0 ≤ Z j w) (i j : Candidate m n) :
    0 ≤ side μ Z i j := by
  unfold side
  split
  · exact mul_nonneg (sq_nonneg _) (mean_nn μ (fun w => mul_nonneg (hz i w) (hz j w)))
  · exact le_rfl

omit [NeZero n] in
private lemma sum_side :
    (∑ i, ∑ j, side μ Z i j) = ((n : ℝ)⁻¹)^2 *
      ∑ i, ∑ j ∈ univ.filter (later i), mean μ (fun w => Z i w * Z j w) := by
  simp only [side, sum_filter, mul_sum, mul_ite, mul_zero]

theorem band_square_le (d : ℝ) (hz : ∀ j w, 0 ≤ Z j w) (hu : ∀ j w, Z j w ≤ d) :
    mean (bandLaw m n μ) (fun x => (band Z x)^2) ≤
      (2 * (n : ℝ))⁻¹ * (d * ∑ i, mean μ (Z i)) +
        2 * (((n : ℝ)⁻¹)^2 *
          ∑ i, ∑ j ∈ univ.filter (later i), mean μ (fun w => Z i w * Z j w)) := by
  let main (i : Candidate m n) := (2 * (n : ℝ))⁻¹ * (d * mean μ (Z i))
  have he (i j : Candidate m n) :
      entry μ Z i j ≤ (if i = j then main i else 0) + side μ Z i j + side μ Z j i := by
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      exact (square_entry_le μ Z d hz hu i).trans
        ((le_add_of_nonneg_right (side_nn μ Z hz i i)).trans
          (le_add_of_nonneg_right (side_nn μ Z hz i i)))
    rw [if_neg hij, zero_add]
    by_cases h : later i j
    · refine le_add_of_le_of_nonneg ?_ (side_nn μ Z hz j i)
      rw [side, if_pos h]
      exact off_entry_le μ Z hz i j hij
    by_cases h' : later j i
    · refine le_add_of_nonneg_of_le (side_nn μ Z hz i j) ?_
      rw [side, if_pos h']
      have hc : entry μ Z i j = entry μ Z j i := by
        simp only [entry, mul_comm]
      rw [hc]
      exact off_entry_le μ Z hz j i (Ne.symm hij)
    unfold entry
    rw [takeAge_exclusive i j hij h h', zero_mul]
    exact add_nonneg (side_nn μ Z hz i j) (side_nn μ Z hz j i)
  rw [band_square]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => he i j).trans ?_
  simp only [sum_add_distrib, Fintype.sum_ite_eq]
  rw [show (∑ i, ∑ j, side μ Z j i) = ∑ i, ∑ j, side μ Z i j from sum_comm,
    sum_side]
  simp only [main, ← mul_sum]
  exact le_of_eq (by ring)

end DiagonalOverlap
