import BilinearMoments.Rates

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


variable (A : Submodule K (V →ₗ[K] X))
  [FiniteDimensional K V] [FiniteDimensional K X]

omit [FiniteDimensional K V] [FiniteDimensional K X] in
lemma slice_top : slice A ⊤ = A :=
  le_antisymm (slice_le A _) (fun _ h => ⟨h,fun _ => Submodule.mem_top⟩)

/-- A maximizing subspace at slope j/m, denominators cleared. -/
def Winner (m j : ℕ) (P : Submodule K X) : Prop :=
  ∀ Q : Submodule K X, m*finrank K (slice A Q) + j*finrank K P ≤
    m*finrank K (slice A P) + j*finrank K Q

omit [FiniteDimensional K V] in
lemma Winner.exists' [Finite K] (m j : ℕ) : ∃ P, Winner A m j P := by
  haveI : Finite X := Module.finite_of_finite K
  haveI : Finite (Submodule K X) :=
    Finite.of_injective (fun P : Submodule K X => (P : Set X)) SetLike.coe_injective
  letI := Fintype.ofFinite (Submodule K X)
  obtain ⟨P,_,hp⟩ := exists_max_image univ
    (fun P : Submodule K X => ((m*finrank K (slice A P) : ℕ):ℤ) - ↑(j*finrank K P))
    univ_nonempty
  refine ⟨P,fun Q => ?_⟩
  have := hp Q (mem_univ _)
  omega

variable {A} {P Q : Submodule K X}

lemma Winner.nested (hP : Winner A m j P) (hQ : Winner A m v Q) (hj : j < v) :
    Q ≤ P := by
  have h₀ := Nat.mul_le_mul_left m (slice_smod A P Q)
  rw [mul_add,mul_add] at h₀
  have h₁ := congrArg (j*·) (P.finrank_sup_add_finrank_inf_eq Q)
  dsimp only at h₁
  rw [mul_add,mul_add] at h₁
  have h₂ := hP (P ⊔ Q)
  have h₃ := hQ (P ⊓ Q)
  suffices hh : finrank K Q ≤ finrank K ↥(P ⊓ Q) from
    inf_eq_right.mp (Submodule.eq_of_le_of_finrank_eq inf_le_right
      (le_antisymm (Submodule.finrank_mono inf_le_right) hh))
  by_contra! hn
  have h₄ := Nat.mul_lt_mul_of_pos_left hn (Nat.sub_pos_of_lt hj)
  rw [Nat.sub_mul,Nat.sub_mul] at h₄
  have h₅ := Nat.mul_le_mul_right (finrank K Q) hj.le
  have h₆ := Nat.mul_le_mul_right (finrank K ↥(P ⊓ Q)) hj.le
  omega

omit [FiniteDimensional K V] [FiniteDimensional K X] in
lemma Winner.step (hP : Winner A m j P) (hQ : Winner A m (j+1) Q) :
    j * (finrank K P - finrank K Q) ≤ m * (finrank K (slice A P) - finrank K (slice A Q)) ∧
    m * (finrank K (slice A P) - finrank K (slice A Q)) ≤
      (j+1) * (finrank K P - finrank K Q) := by
  have h₁ := hP Q
  have h₂ := hQ P
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_sub]
  omega


end BilinearMoments
end
