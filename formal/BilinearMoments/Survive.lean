import BilinearMoments.Terminal

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


def Alive (u : V →ₗ[K] X) (j : ℕ) (f : Fin N → V) : Prop :=
  ∀ i : Fin N, i.val < j → u (f i) = 0

def pool (A : Submodule K (V →ₗ[K] X)) (f : Fin N → V) (j : ℕ) :
    Submodule K (V →ₗ[K] X) where
  carrier := {u | u ∈ A ∧ Alive u j f}
  add_mem' h g := ⟨add_mem h.1 g.1,fun i hi => by
    rw [LinearMap.add_apply,h.2 i hi,g.2 i hi,add_zero]⟩
  zero_mem' := ⟨zero_mem _,fun _ _ => rfl⟩
  smul_mem' a _ h := ⟨A.smul_mem a h.1,fun i hi => by
    rw [LinearMap.smul_apply,h.2 i hi,smul_zero]⟩

lemma prefix_card (h : j ≤ N) : #{i : Fin N | i.val < j} = j := by
  rcases h.eq_or_lt with rfl|h
  · simp
  have he : ({i : Fin N | i.val < j} : Finset (Fin N)) = Iio (⟨j,h⟩ : Fin N) := by
    ext i
    simp [Fin.lt_def]
  rw [he,Fin.card_Iio]

variable [Fintype K] [Fintype V] [FiniteDimensional K V]

lemma survive (u : V →ₗ[K] X) (h : j ≤ N) :
    #{f : Fin N → V | Alive u j f} * (Fintype.card K)^(j*finrank K (LinearMap.range u)) =
      Fintype.card (Fin N → V) := by
  let R := LinearMap.range u
  let ker : Finset V := {x | u x = 0}
  have hk : #ker = Fintype.card K ^ finrank K (LinearMap.ker u) := by
    letI := Fintype.ofFinite (LinearMap.ker u)
    have he : #ker = Fintype.card (LinearMap.ker u) := by
      change #ker = Fintype.card {x // x ∈ LinearMap.ker u}
      rw [Fintype.card_subtype]
      apply congrArg Finset.card
      ext
      simp [ker]
    rw [he,Module.card_eq_pow_finrank (K := K)]
  let p : Fin N → Finset V := fun i => if i.val < j then ker else univ
  have he : ({f : Fin N → V | Alive u j f} : Finset (Fin N → V)) = Fintype.piFinset p := by
    ext f
    simp only [Fintype.mem_piFinset,mem_filter,mem_univ,true_and,Alive,p,ker]
    exact forall_congr' (fun i => by by_cases hi : i.val < j <;> simp [hi])
  have hq : Fintype.card K ^ (j * finrank K R) =
      ∏ i : Fin N, if i.val < j then Fintype.card K ^ finrank K R else 1 := by
    rw [← prod_filter,prod_const,prefix_card h,Nat.mul_comm j,pow_mul]
  rw [he,Fintype.card_piFinset,hq,← prod_mul_distrib,Fintype.card_fun,
    ←card_univ (α := Fin N),←prod_const]
  apply prod_congr rfl
  intro i _
  by_cases hi : i.val < j
  · rw [show p i = ker from if_pos hi,if_pos hi,hk,←pow_add,add_comm]
    rw [show finrank K R + finrank K (LinearMap.ker u) = finrank K V from
      u.finrank_range_add_finrank_ker]
    exact (Module.card_eq_pow_finrank (K:=K) (V:=V)).symm
  · rw [show p i = univ from if_neg hi,if_neg hi,mul_one,card_univ]


end BilinearMoments
end
