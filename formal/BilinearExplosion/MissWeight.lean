import BilinearExplosion.RowToll

noncomputable section
namespace BilinearExplosion
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


open BilinearMoments

variable {Y : Type} [AddCommGroup Y] [Module K Y] (g : Fin N → X →ₗ[K] Y)
  (A : Submodule K (V →ₗ[K] X))
  [Fintype K] [Fintype V] [FiniteDimensional K V] [FiniteDimensional K X]

def bad (u : V →ₗ[K] X) (f : Fin N → V) : Prop := u ≠ 0 ∧ missed g u f

lemma miss_fiber [Fintype A] (P : Submodule K X)
    (h : P ≠ ⊥ → finrank K (slice A P) + b ≤ toll g P) :
    (∑ u : A with LinearMap.range u.val = P,
      #{f : Fin N → V | bad g u.val f}) * Fintype.card K^b ≤
      Fintype.card (Fin N → V) := by
  by_cases hp : P = ⊥
  · subst P
    rw [sum_eq_zero,zero_mul]
    · exact Nat.zero_le _
    intro u hu
    have hz := LinearMap.range_eq_bot.mp (mem_filter.mp hu).2
    simp [bad,hz]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Fintype.card K^finrank K (slice A P)
    from by positivity)
  rw [← mul_assoc,mul_comm (_ ^ _),mul_assoc,←pow_add,sum_mul]
  calc
    _ ≤ ∑ u : A with LinearMap.range u.val = P, Fintype.card (Fin N → V) := by
      refine sum_le_sum (fun u hu => ?_)
      have he := miss_count g u.val
      rw [(mem_filter.mp hu).2] at he
      rw [← he]
      apply Nat.mul_le_mul
      · apply card_le_card
        intro f hf
        exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hf).2.2⟩
      exact Nat.pow_le_pow_right (by positivity) (h hp)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact Nat.mul_le_mul_right _ (range_cap A P)

omit [Fintype K] [FiniteDimensional K V] [FiniteDimensional K X] in
lemma miss_sum [Fintype A] :
    (∑ u : A, #{f : Fin N → V | bad g u.val f}) =
      ∑ f : Fin N → V, #{u : A | bad g u.val f} := by
  calc
    _ = ∑ u : A, ∑ f : Fin N → V, if bad g u.val f then 1 else 0 := by
      simp [sum_boole]
    _ = _ := by rw [sum_comm];simp [sum_boole]

end BilinearExplosion
end
