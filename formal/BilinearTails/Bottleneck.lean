import BilinearTails.RowBudget

noncomputable section
namespace BilinearTails
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

open BilinearExplosion BilinearMoments

variable [Fintype ι] [FiniteDimensional K V]
variable (U : ι → Submodule K (Dual K V)) (B : ι → Bi K V)

/-- Deleting one summand of a relation leaves a sum known exactly. -/
theorem drop_rank (hb : ∀ x, pack B x ∈ relations U)
    (ha : ∀ i, ZeroDiag (B i)) (i : ι) :
    ∑ j, rk (B j) ≤ 2 * rk (B i) + 2 * finrank K (drop U i) := by
  let C : ι → Bi K V := fun j => if j = i then 0 else B j
  have hC (j : ι) : ZeroDiag (C j) := by
    by_cases h : j = i
    · simp [C,h,ZeroDiag]
    rw [show C j = B j from if_neg h]
    exact ha j
  have hj := joint_loss C hC
  have a : relations (spaces C) ≤ drop U i := by
    intro x hx
    have hr (j : ι) : x j ∈ LinearMap.range (C j) := hx.1 j
    have hi : x i = 0 := by
      obtain ⟨y,hy⟩ := hr i
      rw [← hy];simp [C]
    refine ⟨⟨fun j => ?_,hx.2⟩,hi⟩
    by_cases h : j = i
    · rw [h,hi];exact Submodule.zero_mem _
    obtain ⟨y,hy⟩ := hr j
    rw [← hy,show C j = B j from if_neg h]
    exact (hb y).1 j
  have a' := Submodule.finrank_mono a
  have b : LinearMap.range (summation.comp (pack C)) ≤ LinearMap.range (B i) := by
    rintro _ ⟨y,rfl⟩
    refine ⟨-y,?_⟩
    have hs : ∑ j, B j y = 0 := by
      have h := (hb y).2
      change summation (pack B y) = 0 at h
      rw [addall] at h
      exact h
    rw [map_neg,LinearMap.comp_apply,addall]
    change -B i y = ∑ j, C j y
    rw [← zero_add (-B i y), ← hs, ← sub_eq_add_neg, ← sum_erase_eq_sub (mem_univ i)]
    rw [← add_sum_erase univ (fun j => C j y) (mem_univ i),show C i = 0 from if_pos rfl,
      LinearMap.zero_apply,zero_add]
    apply sum_congr rfl
    intro j h
    rw [show C j = B j from if_neg (mem_erase.mp h).1]
  have b' : finrank K (LinearMap.range (summation.comp (pack C))) ≤ rk (B i) :=
    Submodule.finrank_mono b
  have c : (∑ j, rk (B j)) = rk (B i) + ∑ j, rk (C j) := by
    rw [← add_sum_erase univ (fun j => rk (B j)) (mem_univ i),
        ← add_sum_erase univ (fun j => rk (C j)) (mem_univ i)]
    have hz : rk (C i) = 0 := by simp [C,rk]
    rw [hz,zero_add]
    congr 1
    apply sum_congr rfl
    intro j h
    rw [show C j = B j from if_neg (mem_erase.mp h).1]
  rw [c]
  have hh := hj.trans (Nat.add_le_add b' (Nat.mul_le_mul_left 2 a'))
  exact (Nat.add_le_add_left hh (rk (B i))).trans_eq (by rw [← add_assoc,two_mul (rk (B i))])

theorem ranks_of_drops (hb : ∀ x, pack B x ∈ relations U) (ha : ∀ i, ZeroDiag (B i)) :
    (Fintype.card ι - 2) * (∑ j, rk (B j)) ≤ 2 * ∑ i, finrank K (drop U i) := by
  have h := sum_le_sum (s:=univ) (fun i _ => drop_rank U B hb ha i)
  rw [sum_const,card_univ,smul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum] at h
  rw [Nat.sub_mul]
  omega

end BilinearTails
end
