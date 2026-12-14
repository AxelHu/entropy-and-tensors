import LayerCriterion.Tensor
import LayerCriterion.Patch

/-! Simultaneous splitting and determination of the full kernel.
The displayed retraction works for every target module. -/
namespace LayerCriterion
open Submodule Finset PiTensorProduct
noncomputable section
variable {R : Type*} [CommRing R]
variable {ι : Type*} {X A : ι → Type*} {W : Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [AddCommGroup W] [Module R W]
variable (f : ∀ i, X i →ₗ[R] A i)

lemma slices_factor {T : MultilinearMap R X W} (ht : T ∈ Slices W f) :
    ∃ a : Ports f →ₗ[R] W, a.comp (corner f) = lift T := by
  apply Submodule.iSup_induction (Slot W f)
    (motive := fun S => ∃ a : Ports f →ₗ[R] W, a.comp (corner f) = lift S) ht
  · intro i S h
    let k := (port f i).liftQ (lift S) ((slot_kernel f i).mp h)
    exact ⟨k.comp (LinearMap.proj i),LinearMap.ext fun _ => rfl⟩
  · exact ⟨0,by simp⟩
  · rintro S T ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨a+b,by rw [LinearMap.add_comp,ha,hb,map_add]⟩

def SplitLayers : Prop :=
  ∃ d : Ports f →ₗ[R] ((PiTensorProduct R X) ⧸ gates f),
    d.comp (corner f) = (gates f).mkQ

lemma kernel_of_split (s : SplitLayers f) : (corner f).ker = gates f := by
  refine le_antisymm ?_ (gates_le f)
  obtain ⟨d,hd⟩ := s
  intro x hx
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, ← hd, LinearMap.comp_apply,
      LinearMap.mem_ker.mp hx,map_zero]

theorem arithmetical_split [Finite ι] [∀ i, Module.FinitePresentation R (A i)]
    (h : Arithmetic R) (sur : ∀ i, Function.Surjective (f i)) : SplitLayers f := by
  let T := lift.symm (gates f).mkQ
  have e : lift T = (gates f).mkQ := LinearEquiv.apply_symm_apply _ _
  have p : Layer f T := (layer_kernel f).mpr (by rw [e,ker_mkQ])
  obtain ⟨d,hd⟩ := slices_factor f ((arithmetical_layer_criterion h f sur T).mp p)
  exact ⟨d,hd.trans e⟩

theorem arithmetical_kernel [Finite ι] [∀ i, Module.FinitePresentation R (A i)]
    (h : Arithmetic R) (sur : ∀ i, Function.Surjective (f i)) : (corner f).ker = gates f :=
  kernel_of_split f (arithmetical_split f h sur)

end
end LayerCriterion
