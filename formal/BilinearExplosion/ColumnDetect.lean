import BilinearExplosion.Packing
import BilinearExplosion.NestedRows
import BilinearMoments.Contraction

noncomputable section
namespace BilinearExplosion
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


open BilinearMoments

abbrev VC (K V X : Type) [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup X] [Module K X] := V →ₗ[K] V →ₗ[K] X

def scalar (l : Dual K X) : VC K V X →ₗ[K] Bi K V where
  toFun B :=
    { toFun := fun y => l.comp (B y)
      map_add' := by intro x y; ext; simp [map_add]
      map_smul' := by intro a x; ext; simp }
  map_add' := by intro B C; ext; simp
  map_smul' := by intro a B; ext; simp

lemma scalar_apply (l : Dual K X) (B : VC K V X) (x y : V) :
    scalar l B x y = l (B x y) := rfl

variable {L : ι → Dual K X} {n : ι → ℕ}
  {A : Submodule K (V →ₗ[K] X)} {B : Submodule K (VC K V X)}
  (h : Compatible A B) {f : Fin N → V}

include h in
lemma scalar_zero {C : VC K V X} (hc : C ∈ B) (l : Dual K X) :
    ZeroDiag (scalar l C) := fun x => by
  rw [scalar_apply,(h C hc x).2,map_zero]

include h in
theorem column_detect (hr : ReadRows L n A f) {C : VC K V X} (hc : C ∈ B)
    (he : ∀ i, pull (columnSpan (K := K) n f i).subtype (scalar (L i) C) = 0) :
    C = 0 := by
  have hz (j : Fin N) : C (f j) = 0 := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      apply hr _ (h C hc (f j)).1
      intro i k hk
      by_cases hj : j.val < n i
      · let u : columnSpan (K := K) n f i := ⟨_,col_mem _ f hj⟩
        let v : columnSpan (K := K) n f i := ⟨_,col_mem _ f hk⟩
        exact congrArg (fun F : Bi K (columnSpan (K := K) n f i) => F u v) (he i)
      rw [flip_zero h C hc (f j) (f k) (ih k (show k.val < j.val by omega)),map_zero]
  apply LinearMap.ext
  intro x
  apply hr _ (h C hc x).1
  intro i j _
  rw [flip_zero h C hc x (f j) (hz j),map_zero]


end BilinearExplosion
end
