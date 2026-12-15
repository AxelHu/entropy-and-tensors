import BilinearExplosion.MissWeight

noncomputable section
namespace BilinearExplosion
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


open BilinearMoments

variable {Y : Type} [AddCommGroup Y] [Module K Y] (g : Fin N → X →ₗ[K] Y)
  (A : Submodule K (V →ₗ[K] X))
  [Finite K] [FiniteDimensional K V] [FiniteDimensional K X]

lemma nested_detect
    (h : ∀ P : Submodule K X, P ≠ ⊥ →
      finrank K (slice A P) + ((finrank K X)^2 + 1) ≤ toll g P) :
    ∃ f : Fin N → V, ∀ u ∈ A, missed g u f → u = 0 := by
  haveI : Finite A := Module.finite_of_finite K
  haveI : Finite V := Module.finite_of_finite K
  haveI : Finite X := Module.finite_of_finite K
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite A
  letI := Fintype.ofFinite K
  letI : Finite (Submodule K X) := Finite.of_injective
    (fun P : Submodule K X => (P : Set X)) SetLike.coe_injective
  letI := Fintype.ofFinite (Submodule K X)
  let M := (finrank K X)^2
  let Q := Fintype.card K
  let n := Fintype.card (Fin N → V)
  have hc : (∑ f : Fin N → V, #{u : A | bad g u.val f}) * Q^(M+1) ≤ Q^M * n := by
    rw [←miss_sum g A,←sum_fiberwise univ (fun u : A => LinearMap.range u.val),sum_mul]
    calc
      _ ≤ ∑ _ : Submodule K X, n :=
        sum_le_sum (fun P _ => miss_fiber g A P (h P))
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul,card_univ]
        exact Nat.mul_le_mul_right _ (full_card (K:=K) (X:=X))
  by_contra! hn
  have hl : n ≤ (∑ f : Fin N → V, #{u : A | bad g u.val f}) := by
    calc
      n = ∑ _ : Fin N → V, 1 := by simp [n]
      _ ≤ _ := by
        refine sum_le_sum (fun f _ => ?_)
        obtain ⟨u,hu,hm,hne⟩ := hn f
        exact card_pos.mpr ⟨⟨u,hu⟩,mem_filter.mpr ⟨mem_univ _,hne,hm⟩⟩
  have hh : Q^M * n < n * Q^(M+1) := by
    rw [mul_comm _ n]
    have hq : 1 < Q := Fintype.one_lt_card
    exact Nat.mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hq (Nat.lt_succ_self _))
      (show 0 < n from Fintype.card_pos)
  exact (not_lt_of_ge ((Nat.mul_le_mul_right _ hl).trans hc)) hh


end BilinearExplosion
end
