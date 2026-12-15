import BilinearExplosion.ReadPack

noncomputable section
namespace BilinearExplosion
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

open BilinearMoments

variable
  {A : Submodule K (V →ₗ[K] X)} {B : Submodule K (VC K V X)}


def scalarFamily (B : Submodule K (VC K V X)) (L : ι → Dual K X) :
    ι → ↥B →ₗ[K] Bi K V := fun i => (scalar (V := V) (L i)).comp B.subtype

lemma sf_apply (L : ι → Dual K X) (C : B) (i : ι) :
    scalarFamily B L i C = scalar (L i) C.val := rfl

lemma sf_alt (h : Compatible A B) (L : ι → Dual K X) (i : ι) (u : B) :
    ZeroDiag (scalarFamily B L i u) := by
  rw [sf_apply]
  exact scalar_zero h u.property (L i)

lemma sf_inj (h : Compatible A B) {L : ι → Dual K X} {n : ι → ℕ}
    {f : Fin N → V} (hf : ReadRows L n A f) (x : B)
    (hx : ∀ i, pull (columnSpan (K := K) n f i).subtype (scalarFamily B L i x) = 0) :
    x = 0 := by
  apply Subtype.ext
  change x.val = 0
  apply column_detect h hf x.property
  intro i
  rw [←sf_apply]
  exact hx i
end BilinearExplosion
end
