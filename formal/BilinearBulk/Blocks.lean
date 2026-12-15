import BilinearBulk.Cut

noncomputable section
namespace BilinearBulk
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

open BilinearExplosion BilinearTails BilinearMoments

abbrev rest (D : ι → Submodule K V) (i : ι) := ⨆ j, ⨆ (_ : j ≠ i), D j
abbrev split (D : ι → Submodule K V) := ∀ i, Disjoint (D i) (rest D i)
abbrev cod (D : Submodule K V) := finrank K V - finrank K D

variable (D : ι → Submodule K V) (Z : ι → Submodule K X)

lemma join (A : V →ₗ[K] X) (h : ∀ i, ∀ x ∈ D i, A x ∈ Z i)
    (i : ι) (x : V) (hx : x ∈ rest D i) : A x ∈ rest Z i := by
  have a : rest D i ≤ (rest Z i).comap A := by
    apply iSup_le
    intro j
    apply iSup_le
    intro g v hv
    exact (le_iSup₂ (f:=fun j (_ : j ≠ i) => Z j) j g) (h j v hv)
  exact a hx

variable [FiniteDimensional K V] [FiniteDimensional K X]

lemma overlap_cod (U W : Submodule K V) : cod (W.comap U.subtype) ≤ cod W := by
  have a : (W.comap U.subtype).map U.subtype = U ⊓ W := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.2,hy⟩
    intro h
    exact ⟨⟨_,h.1⟩,h.2,rfl⟩
  have b := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [← a,Submodule.finrank_map_subtype_eq] at b
  have c := (U ⊔ W).finrank_le
  unfold cod
  omega

lemma one_block (A : Rect K V X) (h : ∀ f ∈ A, ∀ i, ∀ x ∈ D i, f x ∈ Z i)
    (hz : split Z) (i : ι) :
    finrank K (A.map (restrictRows (D i))) ≤ cod (rest D i) * finrank K (Z i) := by
  let C := (rest D i).comap (D i).subtype
  refine le_trans (cut _ C (Z i) ?_ ?_) (Nat.mul_le_mul_right _ (overlap_cod _ _))
  · rintro _ ⟨f,hf,rfl⟩ x
    exact h f hf i x x.2
  rintro _ ⟨f,hf,rfl⟩ x hx
  exact disjoint_iff_inf_le.mp (hz i) (show f x ∈ Z i ⊓ rest Z i from
    ⟨h f hf i x x.2,join D Z f (h f hf) i x hx⟩)

lemma cross (A : Rect K V X) (h : ∀ f ∈ A, ∀ i, ∀ x ∈ D i, f x ∈ Z i)
    (hz : split Z) (S : Finset ι) :
    finrank K A ≤ finrank K ↥(A ⊓ LinearMap.ker (restrictRows (⨆ i ∈ S, D i))) +
        ∑ i ∈ S, cod (rest D i) * finrank K (Z i) := by
  induction S using Finset.induction_on generalizing A with
  | empty =>
    simp only [sum_empty,add_zero]
    apply Submodule.finrank_mono
    intro f hf
    refine ⟨hf,?_⟩
    apply LinearMap.ext
    intro x
    change f x.val = 0
    have hx := x.2
    simp at hx
    simp [hx]
  | @insert a S ha ih =>
    let T := A ⊓ LinearMap.ker (restrictRows (D a))
    have hw := ih T (fun f hf => h f hf.1)
    have hb : (T ⊓ LinearMap.ker (restrictRows (⨆ i ∈ S, D i))) ≤
        (A ⊓ LinearMap.ker (restrictRows (⨆ i ∈ insert a S, D i))) := by
      intro f hf
      refine ⟨hf.1.1,?_⟩
      apply LinearMap.ext
      intro x
      have hm : (⨆ i ∈ insert a S, D i) ≤ LinearMap.ker f := by
        refine iSup₂_le fun i hi y hy => ?_
        rcases mem_insert.mp hi with rfl|hi
        · exact DFunLike.congr_fun (show restrictRows (D i) f = 0 from hf.1.2) ⟨y,hy⟩
        exact DFunLike.congr_fun (show restrictRows (⨆ i ∈ S, D i) f = 0 from hf.2)
          ⟨y,(le_iSup₂ (f:=fun j (_ : j ∈ S) => D j) i hi) hy⟩
      exact hm x.2
    have hv := FactorialThreshold.image_cost (K:=K) (V:=V →ₗ[K] X)
      (W:=D a →ₗ[K] X) (restrictRows (D a)) A
    have hx := Submodule.finrank_mono hb
    have hy := one_block D Z A h hz a
    rw [sum_insert ha]
    unfold T at *
    omega


end BilinearBulk
end
