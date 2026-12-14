import LayerCriterion.Unrestricted

/-! Splitting the image without specifying the kernel. The form with
target the coimage avoids choosing an identification with the range. -/
namespace LayerCriterion
open Submodule Finset PiTensorProduct
noncomputable section
variable {R : Type*} [CommRing R]
variable {ι : Type*} {X A : ι → Type*} {W : Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [AddCommGroup W] [Module R W]
variable (f : ∀ i, X i →ₗ[R] A i)

def SplitImage : Prop :=
  ∃ d : Ports f →ₗ[R] ((PiTensorProduct R X) ⧸ (corner f).ker),
    d.comp (corner f) = (corner f).ker.mkQ

lemma split_image (h : SplitLayers f) : SplitImage f := by
  unfold SplitImage
  rwa [kernel_of_split f h]

lemma sum_of_transfer [Fintype ι] {T : MultilinearMap R X W}
    (k : Ports f →ₗ[R] W) (eq : k.comp (corner f) = lift T) :
    T ∈ Slices W f := by
  classical
  let s := fun i => LinearMap.single R (fun j => (PiTensorProduct R X) ⧸ port f j) i
  let g := fun i => (k.comp (s i)).comp (port f i).mkQ
  have e : lift T = ∑ i, g i := by
    rw [← eq]
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply,LinearMap.sum_apply]
    change k (corner f x) = ∑ i, k (s i ((corner f x) i))
    rw [← map_sum]
    apply congrArg k
    funext i
    rw [Finset.sum_apply,sum_eq_single i]
    · simp [s]
    · intro j _ n
      simp [s,Pi.single_eq_of_ne (Ne.symm n)]
    · simp
  have d : T = ∑ i, (lift.symm (g i)) := by
    apply lift.injective
    rw [e,map_sum];simp only [LinearEquiv.apply_symm_apply]
  rw [d]
  apply Submodule.sum_mem
  intro i _
  apply Submodule.mem_iSup_of_mem (p := Slot W f) i
  rw [slot_kernel,LinearEquiv.apply_symm_apply]
  intro x hx
  change k (s i ((port f i).mkQ x)) = 0
  rw [mkQ_apply,(Submodule.Quotient.mk_eq_zero _).mpr hx,map_zero,map_zero]

lemma slices_if_image [Finite ι] (h : SplitImage f) {T : MultilinearMap R X W}
    (e : (corner f).ker ≤ (lift T).ker) : T ∈ Slices W f := by
  classical
  letI := Fintype.ofFinite ι
  obtain ⟨d,hd⟩ := h
  apply sum_of_transfer f (((corner f).ker.liftQ (lift T) e).comp d)
  rw [LinearMap.comp_assoc,hd]
  exact LinearMap.ext fun _ => rfl

end
end LayerCriterion
