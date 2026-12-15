import BilinearExplosion.DetDepth

noncomputable section
namespace BilinearExplosion
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

variable [FiniteDimensional K V]

lemma minor_at (A : V →ₗ[K] X) :
    ∃ (L : (Fin (finrank K A.range) → K) →ₗ[K] V)
      (R : X →ₗ[K] Fin (finrank K A.range) → K),
      R.comp (A.comp L) = LinearMap.id := by
  let e := (finBasis K A.range).equivFun
  obtain ⟨f,hf⟩ := LinearMap.exists_rightInverse_of_surjective A.rangeRestrict
    A.range_rangeRestrict
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective A.range.subtype
    (Submodule.ker_subtype _)
  refine ⟨f.comp e.symm.toLinearMap,e.toLinearMap.comp g,?_⟩
  apply LinearMap.ext
  intro x
  change e (g (A.range.subtype (A.rangeRestrict (f (e.symm x))))) = x
  rw [show A.rangeRestrict (f (e.symm x)) = e.symm x from
    LinearMap.congr_fun hf (e.symm x), show g (A.range.subtype (e.symm x)) = e.symm x from
    LinearMap.congr_fun hg (e.symm x),e.apply_symm_apply]

lemma minor_le (A : V →ₗ[K] X) (L : (Fin n → K) →ₗ[K] V)
    (R : X →ₗ[K] Fin n → K) (h : (R.comp (A.comp L)).det ≠ 0) :
    n ≤ finrank K A.range := by
  have hs : Surjective (R.comp (A.comp L)) := by
    intro x
    obtain ⟨y,hy⟩ := (LinearMap.equivOfIsUnitDet (isUnit_iff_ne_zero.mpr h)).surjective x
    exact ⟨y,by simpa using hy⟩
  have he : LinearMap.range (R.comp (A.comp L)) ≤ (LinearMap.range A).map R := by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,⟨L x,rfl⟩,rfl⟩
  rw [LinearMap.range_eq_top.mpr hs] at he
  have hh := (Submodule.finrank_mono he).trans (Submodule.finrank_map_le _ _)
  simpa using hh

end BilinearExplosion
end
