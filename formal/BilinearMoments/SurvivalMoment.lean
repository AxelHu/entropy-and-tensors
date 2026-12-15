import BilinearMoments.Incidence

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


variable (A : Submodule K (V →ₗ[K] X))
  [Fintype K] [Fintype V] [FiniteDimensional K V] [FiniteDimensional K X] [Nontrivial X]

lemma fiber_charge [Fintype A] (h : j ≤ N) (P : Submodule K X) :
    (∑ u : A with LinearMap.range u.val = P,
      (#{f : Fin N → V | Alive u.val j f} : ℝ)) ≤
    (Fintype.card (Fin N → V):ℝ) * Lines.term (Fintype.card K) j (tableau A) P := by
  unfold Lines.term
  rw [←mul_div_assoc,le_div_iff₀ (by positivity),sum_mul]
  calc
    _ = ∑ u : A with LinearMap.range u.val = P, (Fintype.card (Fin N → V):ℝ) := by
      refine sum_congr rfl ?_
      intro u hu
      have hr : finrank K (LinearMap.range u.val) = finrank K P := congrArg (fun R : Submodule K X => finrank K R) (mem_filter.mp hu).2
      simp only [tableau]
      rw [←hr]
      exact_mod_cast survive u.val h
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast range_cap A P) (by positivity)

lemma survival_moment [Fintype (Submodule K X)] (h : j ≤ N) :
    (∑ f : Fin N → V, (Fintype.card K:ℝ) ^ finrank K (pool A f j)) ≤
    (Fintype.card (Fin N → V):ℝ) * ∑ P, Lines.term (Fintype.card K) j (tableau A) P := by
  haveI : Finite A := Module.finite_of_finite K
  letI := Fintype.ofFinite A
  have he := congrArg (Nat.cast : ℕ → ℝ) (incidence A j N)
  simp only [Nat.cast_sum,Nat.cast_pow] at he
  rw [he,←sum_fiberwise univ (fun u : A => LinearMap.range u.val),mul_sum]
  exact sum_le_sum (fun P _ => fiber_charge A h P)


end BilinearMoments
end
