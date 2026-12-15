import BilinearMoments.Prolongation

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


/-- The discrete triangle rule with optimal rounding error 1/8. -/
lemma triangular (u : ℝ) (h : 0 ≤ u) (N : ℕ) :
    (∑ j ∈ range N, max 0 (u - ((j:ℝ)+1))) ≤ u*(u-1)/2 + 1/8 := by
  induction N generalizing u with
  | zero => rw [sum_range_zero]; nlinarith [sq_nonneg (u-1/2)]
  | succ N ih =>
    rcases le_total u 1 with h1|h1
    · rw [sum_eq_zero (fun j _ => max_eq_left (by linarith [Nat.cast_nonneg (α:=ℝ) j]))]
      nlinarith [sq_nonneg (u-1/2)]
    rw [sum_range_succ']
    have hr : (∑ j ∈ range N, max 0 (u-((↑(j+1:ℕ):ℝ)+1))) =
        ∑ j ∈ range N, max 0 (u-1-((j:ℝ)+1)) := by
      apply sum_congr rfl
      intro j _
      rw [Nat.cast_succ]
      congr 1
      ring
    rw [hr,Nat.cast_zero,zero_add,max_eq_right (by linarith)]
    linarith only [ih (u-1) (by linarith)]

lemma icc_shift {R : Type} [AddCommMonoid R] (g : ℕ → R) (N : ℕ) :
    ∑ j ∈ Icc 1 N, g j = ∑ j ∈ range N, g (j+1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_Icc_succ_top (by omega),ih,sum_range_succ]

lemma slope_sum {a : ℝ} (ha : 0 ≤ a) (w u N : ℕ) (he : (u:ℝ) = w*a) :
    (∑ j ∈ Icc 1 N, ((u - j*w : ℕ):ℝ)) ≤ w*(a*(a-1)/2+1/8) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (triangular a ha N) (Nat.cast_nonneg w))
  rw [icc_shift,mul_sum]
  apply sum_le_sum
  intro j _
  rcases le_total u ((j+1)*w) with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (le_max_left _ _)
  rw [Nat.cast_sub h,he,Nat.cast_mul,Nat.cast_succ]
  nlinarith only [mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (a-(j+1))) (Nat.cast_nonneg w)]


end BilinearMoments
end
