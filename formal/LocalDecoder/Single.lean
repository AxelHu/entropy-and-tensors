import LocalDecoder.Residual

/-! Cost of a single bilinear partner, even without inspecting the
partner beyond the length of its cyclic quotient. -/
namespace LocalDecoder
open Finset
noncomputable section
variable {p n a b c d e t : ℕ} {ι : Type} [Fintype ι]

namespace Fixed
open BiasCompression LayerPacking

variable {C D : Code ι} [NeZero p]

universe v w

theorem fixed_partner (hp : p.Prime) (C : Code ι) (d : ℕ) :
    ∃ K : Submodule ℤ (Input p C), K ≤ Code.U p C ∧
    cod p K ≤ cod p (Code.U p C) + d ∧
    ∀ {Y : Type v} [AddCommGroup Y] (β : Y →ₗ[ℤ] Cyc p d), Function.Surjective β →
    ∀ {W : Type w} [AddCommGroup W] (T : Input p C →ₗ[ℤ] Y →ₗ[ℤ] W),
      (∀ x ∈ Code.U p C, ∀ y ∈ β.ker, T x y = 0) →
      ∃ f g : Input p C →ₗ[ℤ] Y →ₗ[ℤ] W,
        f + g = T ∧ (∀ x ∈ K, ∀ y, f x y = 0) ∧
          (∀ x, ∀ y ∈ β.ker, g x y = 0) := by
  obtain ⟨e,h⟩ := some_window C d
  refine ⟨_,inf_le_left,upgrade_cost hp h,?_⟩
  intro Y _ β hβ W _ T hz
  obtain ⟨x₀,hx⟩ := Code.obs_onto p C 1
  obtain ⟨y₀,hy⟩ := hβ 1
  let F := T.flip y₀
  have hf : ∀ u ∈ Code.U p C, p^d • F u = 0 := by
    intro u hu
    change p^d • T u y₀ = 0
    rw [←map_nsmul]
    apply hz u hu
    rw [LinearMap.mem_ker,map_nsmul,hy,nsmul_eq_mul,mul_one,ZMod.natCast_self]
  let ψ := F - (sectionOf (F x₀) (period hx F hf h)).comp (upgrade p h)
  have kψ : p^d • ψ = 0 := by
    ext x
    exact residual_zero hx F hf h x
  let g := ((sectionOf ψ kψ).comp β).flip
  refine ⟨T-g,g,sub_add_cancel _ _,?_,?_⟩
  · intro x hk y
    have q : ψ x = T x y₀ := by
      have this : upgrade p h x = 0 := hk.2
      simp [ψ,this,F]
    have yk : y - (β y).val • y₀ ∈ β.ker := by
      rw [LinearMap.mem_ker,map_sub,map_nsmul,hy,nsmul_eq_mul,mul_one]
      simp
    have z := hz x hk.1 _ yk
    rw [map_sub,map_nsmul,sub_eq_zero] at z
    change T x y - sectionOf ψ kψ (β y) x = 0
    have r := sectionOf_nat ψ kψ (β y).val
    rw [ZMod.natCast_zmod_val] at r
    rw [r,LinearMap.smul_apply,q,z,sub_self]
  intro x y hy
  change sectionOf ψ kψ (β y) x = 0
  rw [show β y = 0 from hy,map_zero]
  rfl

#print axioms fixed_partner

end Fixed

end
end LocalDecoder
