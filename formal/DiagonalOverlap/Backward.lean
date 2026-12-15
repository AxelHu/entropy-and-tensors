import DiagonalOverlap.Refresh

/-! Transfer a deterministic variance budget along paths to the first and paired moments. -/
noncomputable section
namespace DiagonalOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

variable {I A J : Type*} [Fintype I] [DecidableEq I] [Fintype A] [Fintype J]
  (μ : I → Law A) (S : J → Finset I) (Z : J → (I → A) → ℝ)

def pathTotal (w : I → A) := ∑ j, response μ (S j) (Z j) w

theorem first_identity :
    (∑ j, mean (joint μ) (Z j)) = mean (joint μ) (pathTotal μ S Z) := by
  unfold pathTotal
  rw [mean_sum]
  simp_rw [mean_response]

lemma first_bounds (c C : ℝ) (lower : ∀ w, c ≤ pathTotal μ S Z w)
    (upper : ∀ w, pathTotal μ S Z w ≤ C) :
    c ≤ (∑ j, mean (joint μ) (Z j)) ∧ (∑ j, mean (joint μ) (Z j)) ≤ C := by
  rw [first_identity μ S Z]
  constructor
  · simpa only [mean_const] using mean_mono (joint μ) (f := fun _ => c) lower
  · simpa only [mean_const] using mean_mono (joint μ) (g := fun _ => C) upper

variable (R : J → J → Prop) [DecidableRel R]
  (hz : ∀ j w, 0 ≤ Z j w)
  (adapted : ∀ i j, R i j → ∀ w z, Z i (refresh (S j) w z) = Z i w)

include hz adapted in
lemma backward_row (C : ℝ) (upper : ∀ w, pathTotal μ S Z w ≤ C) (i : J) :
    (∑ j ∈ univ.filter (R i),
        mean (joint μ) (fun w => Z i w * Z j w)) ≤
      mean (joint μ) (Z i) * C := by
  calc
    _ = ∑ j ∈ univ.filter (R i),
        mean (joint μ) (fun w => Z i w * response μ (S j) (Z j) w) :=
      sum_congr rfl fun j hj =>
        (refresh_factor μ (S j) (Z i) (Z j) (adapted i j (mem_filter.mp hj).2)).symm
    _ = mean (joint μ) (fun w => ∑ j ∈ univ.filter (R i),
         Z i w * response μ (S j) (Z j) w) := (mean_sum _ _ _).symm
    _ ≤ mean (joint μ) (fun w => Z i w * C) := by
      apply mean_mono
      intro w
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (hz i w)
      refine le_trans ?_ (upper w)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun j _ _ =>
        mean_nn _ fun _ => hz _ _
    _ = _ := mean_right _ _ _

include hz adapted in
theorem backward_pairs (C : ℝ) (hc : 0 ≤ C) (upper : ∀ w, pathTotal μ S Z w ≤ C) :
    (∑ i, ∑ j ∈ univ.filter (R i),
         mean (joint μ) (fun w => Z i w * Z j w)) ≤ C^2 := by
  have hs : ∑ i, mean (joint μ) (Z i) ≤ C := by
    rw [first_identity μ S Z]
    simpa only [mean_const] using mean_mono (joint μ) (g := fun _ => C) upper
  calc
    _ ≤ ∑ i, mean (joint μ) (Z i) * C :=
      sum_le_sum fun i _ => backward_row μ S Z R hz adapted C upper i
    _ ≤ C^2 := by rw [← sum_mul, sq]; exact mul_le_mul_of_nonneg_right hs hc

end DiagonalOverlap
