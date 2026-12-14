import LayerCriterion.Transfer
import LayerCriterion.Section

/-! The exact kernel for arbitrary channels. The corner inclusion is
split after composing with the constant-map embedding into a reduced power. -/
namespace LayerCriterion
open Submodule Finset PiTensorProduct
noncomputable section
variable {R : Type*} [CommRing R]
variable {ι : Type*} {X A : ι → Type*} {W : Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [AddCommGroup W] [Module R W]
variable (f : ∀ i, X i →ₗ[R] A i)
open Approx Filter

lemma factored_net [Finite ι] (h : Arithmetic R)
    (u : PiTensorProduct R X →ₗ[R] W) (hu : gates f ≤ u.ker) :
    ∃ d : Ports f →ₗ[R] Net R X W,
      d.comp (corner f) = (Approx.diagonal R X W).comp u := by
  let T := PiTensorProduct.lift.symm u
  have e : lift T = u := LinearEquiv.apply_symm_apply _ _
  have p : Layer f T := (layer_kernel f).mpr (by rwa [e])
  obtain ⟨d,hd⟩ := slices_factor f (transfer h p)
  refine ⟨d,hd.trans ?_⟩
  apply PiTensorProduct.ext
  ext x
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,lift.tprod]
  rw [←e,lift.tprod]

theorem arbitrary_kernel [Finite ι] (h : Arithmetic R) : (corner f).ker = gates f := by
  classical
  refine le_antisymm ?_ (gates_le f)
  obtain ⟨d,hd⟩ := factored_net f h (gates f).mkQ (by rw [ker_mkQ])
  intro z hz
  have e := LinearMap.congr_fun hd z
  rw [LinearMap.comp_apply,LinearMap.mem_ker.mp hz,map_zero,LinearMap.comp_apply] at e
  rw [← Submodule.Quotient.mk_eq_zero]
  exact Germ.const_inj.mp e.symm

theorem inclusion_net [Finite ι] (h : Arithmetic R) :
    ∃ d : Ports f →ₗ[R] Net R X ↥(corner f).range,
      ∀ x : (corner f).range, d x.val = Approx.diagonal R X _ x := by
  obtain ⟨d,hd⟩ := factored_net (W := ↥(corner f).range) f h (corner f).rangeRestrict (by
    intro x hx
    rw [LinearMap.mem_ker]
    apply Subtype.ext
    exact LinearMap.mem_ker.mp (gates_le f hx))
  refine ⟨d,?_⟩
  rintro ⟨_,z,rfl⟩
  exact LinearMap.congr_fun hd z

#print axioms arbitrary_kernel
#print axioms inclusion_net

end
end LayerCriterion
