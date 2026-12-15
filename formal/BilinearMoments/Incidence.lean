import BilinearMoments.Survive

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


variable (A : Submodule K (V →ₗ[K] X))
  [Fintype K] [Fintype V] [FiniteDimensional K V] [FiniteDimensional K X] [Fintype A]

omit [Fintype V] in
lemma range_cap (P : Submodule K X) :
    #{u : A | LinearMap.range u.val = P} ≤ Fintype.card K ^ finrank K (slice A P) := by
  let S := {u : A // LinearMap.range u.val = P}
  let e : S → slice A P := fun u => ⟨u.val.val,u.val.property,fun v => by
    exact (show LinearMap.range u.val.val ≤ P from le_of_eq u.property) ⟨v,rfl⟩⟩
  have hin : Injective e := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun t : slice A P => t.val) h))
  haveI : Finite (slice A P) := Module.finite_of_finite K
  letI := Fintype.ofFinite (slice A P)
  rw [← Fintype.card_subtype, ← Module.card_eq_pow_finrank]
  exact Fintype.card_le_of_injective e hin

omit [Fintype V] in
lemma pool_size (j : ℕ) (f : Fin N → V) :
    Fintype.card K ^ finrank K (pool A f j) = #{u : A | Alive u.val j f} := by
  let S := {u : A // Alive u.val j f}
  let e : S ≃ pool A f j := {
    toFun := fun u => ⟨u.val.val,u.val.property,u.property⟩
    invFun := fun u => ⟨⟨u.val,u.property.1⟩,u.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  haveI : Finite (pool A f j) := Module.finite_of_finite K
  letI := Fintype.ofFinite (pool A f j)
  rw [← Fintype.card_subtype, ← Module.card_eq_pow_finrank]
  exact (Fintype.card_congr e).symm

lemma incidence (j N : ℕ) :
    (∑ f : Fin N → V, Fintype.card K ^ finrank K (pool A f j)) =
      ∑ u : A, #{f : Fin N → V | Alive u.val j f} := by
  simp_rw [pool_size]
  have h (P : A → Prop) :
      #{u : A | P u} = ∑ u : A, if P u then (1:ℕ) else 0 := by simp [sum_boole]
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => by simp [sum_boole])


end BilinearMoments
end
