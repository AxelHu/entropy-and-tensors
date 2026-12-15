import BilinearBulk.Twist
import BilinearBulk.Bundle

noncomputable section
namespace BilinearBulk
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

open BilinearExplosion BilinearTails BilinearMoments

variable [FiniteDimensional K V]

/-- Three cross-orthogonality equations in graph coordinates. The fourth
column map J is allowed to be an invertible repair of C-A; the final
assumption charges the resulting discrepancy by restricting the family. -/
theorem graphs (L M R : X →ₗ[K] Bi K V) (A B C D J : V →ₗ[K] V)
    (hi : ∀ z, L z = 0 → M z = 0 → R z = 0 → z = 0)
    (hJ : Surjective J)
    (hp : ∀ z x y, L z x y + M z x (A y) = 0)
    (hq : ∀ z x y, R z x y = M z (B y) x)
    (hz : ∀ z x y, L z x y + M z x (C y) - M z y (D x) + R z (D x) (C y) = 0)
    (hr : ∀ z x y, M z x (J y) = M z x (C y) - M z x (A y)) :
    2*finrank K X ≤ finrank K V*(finrank K V+1) := by
  let H : X →ₗ[K] Bi K V :=
    { toFun := fun z => (M z).compl₁₂ LinearMap.id J
      map_add' := by intros;ext;simp
      map_smul' := by intros;ext;simp }
  have v (z : X) (x : V) (h : H z x = 0) : M z x = 0 := by
    ext y
    obtain ⟨u,rfl⟩ := hJ y
    exact DFunLike.congr_fun h u
  have hi' : Injective H := by
    refine zero_check (K:=K) (X:=X) (W:=Bi K V) H ?_
    intro z hz'
    have he : M z = 0 := by apply LinearMap.ext;intro x;exact v z x (by rw [hz'];rfl)
    refine hi z ?_ he ?_
    · ext x y
      simpa [he] using hp z x y
    · ext x y
      simpa [he] using hq z x y
  rw [← LinearMap.finrank_range_of_inj hi']
  apply twist _ (LinearMap.id - B.comp C)
  rintro _ ⟨z,rfl⟩ x y h
  have h' := v z _ h
  have hv : M z y (D x) = M z (B (C y)) (D x) := by
    rw [LinearMap.sub_apply,LinearMap.id_apply,LinearMap.comp_apply,map_sub] at h'
    rw [sub_eq_zero.mp h']
  change M z x (J y) = 0
  have u := hz z x y
  rw [hq,hv] at u
  rw [hr]
  linear_combination u - hp z x y


end BilinearBulk
end
