import BilinearMoments.Tangent

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


lemma half_sum (N : ℕ) : ∑ i ∈ range N, (1/2:ℝ)^i ≤ 2 := by
  have hx (n : ℕ) : ∑ i ∈ range n, (1/2:ℝ)^i + 2*(1/2:ℝ)^n = 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,pow_succ]; linarith only [ih]
  linarith only [hx N,show 0 ≤ (1/2:ℝ)^N by positivity]

lemma surcharge_sum (m N : ℕ) :
    ∑ i ∈ range N, surcharge m i ≤ (m:ℝ)^2+2 := by
  have h1 : ∑ i ∈ range m, surcharge m i = (m:ℝ)^2 := by
    have hh := sum_congr (s₁ := range m) (s₂ := range m) (f := surcharge m) (g := fun _ => (m:ℝ))
      rfl (fun i h => by rw [surcharge,if_pos (mem_range.mp h)])
    rw [hh,sum_const,card_range,nsmul_eq_mul,sq]
  have h2 : ∑ i ∈ range N, surcharge m (m+i) ≤ 2 := by
    refine le_trans (le_of_eq ?_) (half_sum N)
    apply sum_congr rfl
    intro i _
    rw [surcharge,if_neg (by omega),Nat.add_sub_cancel_left]
  calc
    _ ≤ ∑ i ∈ range (m+N), surcharge m i := sum_le_sum_of_subset_of_nonneg
      (range_mono (by omega)) (fun _ _ _ => surcharge_pos ..)
    _ ≤ _ := by rw [sum_range_add,h1];exact add_le_add le_rfl h2

namespace Lines
variable {A : Lines ι l}

def penalty (l m : ℕ) := (l+1)^2*(m^2+2)

theorem total_surcharge (R : ∀ v, A.Race v) (S : Finset ℕ) (m : ℕ) :
    ∑ v ∈ S, surcharge m (R v).gap ≤ penalty l m := by
  let g (i : ℕ) := (R i).gap
  let T := range (S.sup g + 1)
  have hh (i : ℕ) (hi : i ∈ S) : g i ∈ T := mem_range.mpr (Nat.lt_succ_of_le (le_sup hi))
  rw [← sum_fiberwise_of_maps_to hh]
  calc
    _ ≤ ∑ d ∈ T, ((l+1:ℝ)^2 * surcharge m d) := by
      apply sum_le_sum
      intro d _
      have ht : ∑ i ∈ S with g i = d, surcharge m (R i).gap =
          ∑ _i ∈ S with g _i = d, surcharge m d := by
        apply sum_congr rfl
        intro i hi
        exact congrArg (surcharge m) (mem_filter.mp hi).2
      rw [ht,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast gap_card R S d) (surcharge_pos ..)
    _ ≤ _ := by
      rw [← mul_sum,penalty]
      push_cast
      exact mul_le_mul_of_nonneg_left (surcharge_sum _ _) (by positivity)
end Lines


end BilinearMoments
end
