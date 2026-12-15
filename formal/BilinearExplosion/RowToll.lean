import BilinearMoments.Incidence

noncomputable section
namespace BilinearExplosion
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


open BilinearMoments

variable {Y : Type} [AddCommGroup Y] [Module K Y] (g : Fin N → X →ₗ[K] Y)

def toll (P : Submodule K X) : ℕ := ∑ j, finrank K (P.map (g j))

def missed (u : V →ₗ[K] X) (f : Fin N → V) : Prop := ∀ j, g j (u (f j)) = 0

variable [Fintype K] [Fintype V] [FiniteDimensional K V]

lemma miss_count (u : V →ₗ[K] X) :
    #{f : Fin N → V | missed g u f} * Fintype.card K ^ toll g (LinearMap.range u) =
      Fintype.card (Fin N → V) := by
  let p : Fin N → Finset V := fun i => {x | g i (u x) = 0}
  have he : ({f : Fin N → V | missed g u f} : Finset (Fin N → V)) =
      Fintype.piFinset p := by
    ext f
    simp [Fintype.mem_piFinset,missed,p]
  rw [he,Fintype.card_piFinset,toll,←prod_pow_eq_pow_sum,←prod_mul_distrib,
    Fintype.card_fun,←card_univ (α := Fin N),←prod_const]
  apply prod_congr rfl
  intro i _
  let h := (g i).comp u
  have hk : #(p i) = Fintype.card K ^ finrank K (LinearMap.ker h) := by
    letI := Fintype.ofFinite (LinearMap.ker h)
    have hp : #(p i) = Fintype.card (LinearMap.ker h) := by
      change #(p i) = Fintype.card {x // x ∈ LinearMap.ker h}
      rw [Fintype.card_subtype]
      apply congrArg Finset.card
      ext
      simp [h,p]
    rw [hp,Module.card_eq_pow_finrank (K := K)]
  rw [hk,← LinearMap.range_comp,←pow_add,add_comm,h.finrank_range_add_finrank_ker]
  exact (Module.card_eq_pow_finrank (K:=K) (V:=V)).symm


end BilinearExplosion
end
