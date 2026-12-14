import SliceDescent.Layers
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A contraction of a twisted field product on all but two nonzero
inputs is a perfect pairing. -/
namespace SliceDescent
open Finset Module
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

def couple (f g : L ≃ₐ[K] L) (t : L) (ℓ : L →ₗ[K] K) :
    L →ₗ[K] Dual K L where
  toFun x :=
    { toFun := fun y => ℓ ((f x * g y)*t)
      map_add' := by intro u v; rw [map_add,mul_add,add_mul,map_add]
      map_smul' := by
        intro c y
        rw [map_smul,mul_smul_comm,smul_mul_assoc,map_smul]
        rfl }
  map_add' := by
    intro x y
    ext z
    change ℓ ((f (x+y) * g z)*t) = _ + _
    rw [map_add,add_mul,add_mul,map_add]
    rfl
  map_smul' := by
    intro c x
    ext z
    change ℓ ((f (c • x) * g z)*t) = _
    rw [map_smul,smul_mul_assoc,smul_mul_assoc,map_smul]
    rfl

lemma couple_injective {ℓ : L →ₗ[K] K} (hℓ : ℓ ≠ 0) (f g : L ≃ₐ[K] L)
    {t : L} (ht : t ≠ 0) : Function.Injective (couple f g t ℓ) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hn
  have hh : f x ≠ 0 := (map_ne_zero_iff f f.injective).mpr hn
  apply hℓ
  ext z
  let y := g.symm (z/(f x * t))
  have h : ℓ ((f x * g y)*t) = 0 := LinearMap.congr_fun hx y
  have he : ((f x * g y)*t) = z := by
    rw [mul_right_comm]
    simp only [y,AlgEquiv.apply_symm_apply]
    exact mul_div_cancel₀ _ (mul_ne_zero hh ht)
  rw [he] at h
  exact h

lemma division [FiniteDimensional K L] {ℓ : L →ₗ[K] K} (hℓ : ℓ ≠ 0)
    (f g : L ≃ₐ[K] L) {t : L} (ht : t ≠ 0)
    {A B : Submodule K L} (h : ∀ x ∈ A, ∀ y ∈ B, ℓ ((f x * g y)*t) = 0) :
    finrank K L ≤ cod A + cod B := by
  have hm : A.map (couple f g t ℓ) ≤ B.dualAnnihilator := by
    rintro _ ⟨x,hx,rfl⟩
    exact (B.mem_dualAnnihilator _).mpr (h x hx)
  have e := Submodule.finrank_mono hm
  rw [← (Submodule.equivMapOfInjective _ (couple_injective hℓ f g ht) A).finrank_eq] at e
  have eg := Subspace.finrank_add_finrank_dualAnnihilator_eq B
  unfold cod
  omega

end
end SliceDescent
