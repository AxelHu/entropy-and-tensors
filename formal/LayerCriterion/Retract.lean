import LayerCriterion.Transfer
import LayerCriterion.Complement

/-! Retraction from a reduced power, hence from the finite-sketch solution. -/
namespace LayerCriterion.Approx
open Submodule Finset Filter
noncomputable section
variable {R : Type*} [CommRing R]
variable {ι : Type*} {X A : ι → Type*} {W : Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [AddCommGroup W] [Module R W]
variable {f : ∀ i, X i →ₗ[R] A i} {T : MultilinearMap R X W}
open Chase

lemma divisible (R : Type*) [CommRing R] {ι : Type*} (X : ι → Type*) (W : Type*)
    [AddCommGroup W] [Module R W] :
    RelDiv (diagonal R X W).range := by
  classical
  intro r y
  induction y using Germ.inductionOn with
  | h u =>
    rintro ⟨w,e⟩
    have t : (fun _ : Index R X => w) =ᶠ[atTop] (r • u) := Germ.coe_eq.mp e
    obtain ⟨s,hs⟩ := t.exists
    refine ⟨diagonal R X W (u s),⟨_,rfl⟩,?_⟩
    change w = r • u s at hs
    rw [← map_smul,←hs,e]

lemma retract (h : Arithmetic R) (d : Stops R) (X : ι → Type*) (W : Type*)
    [AddCommGroup W] [Module R W] :
    ∃ v : Net R X W →ₗ[R] W, ∀ x, v (diagonal R X W x) = x := by
  classical
  let u := diagonal R X W
  have inj : Function.Injective u := fun _ _ e => Germ.const_inj.mp e
  obtain ⟨K,hK⟩ := complement h d (divisible R X W)
  let b := LinearEquiv.ofInjective u inj
  refine ⟨b.symm.toLinearMap.comp (u.range.linearProjOfIsCompl K hK),?_⟩
  intro x
  change b.symm ((u.range.linearProjOfIsCompl K hK) (b x).val) = x
  rw [Submodule.linearProjOfIsCompl_apply_left,b.symm_apply_apply]

lemma post {V : Type*} [AddCommGroup V] [Module R V] (l : W →ₗ[R] V)
    (ht : T ∈ Slices W f) : l.compMultilinearMap T ∈ Slices V f := by
  apply Submodule.iSup_induction (Slot W f)
    (motive := fun S => l.compMultilinearMap S ∈ Slices V f) ht
  · intro i S s
    apply Submodule.mem_iSup_of_mem (p := Slot V f) i
    intro x hx;rw [LinearMap.compMultilinearMap_apply,s x hx,map_zero]
  · have e : l.compMultilinearMap (0 : MultilinearMap R X W) = 0 := by ext; simp
    rw [e];exact zero_mem _
  · intro S U hs hu
    have e : l.compMultilinearMap (S+U) = l.compMultilinearMap S + l.compMultilinearMap U := by
      ext; simp
    rw [e];exact add_mem hs hu

theorem unrestricted [Finite ι] (h : Arithmetic R) (d : Stops R) :
    Layer f T ↔ T ∈ Slices W f := by
  refine ⟨fun ht => ?_,layer_of_slices⟩
  obtain ⟨v,hv⟩ := retract h d X W
  have q := post v (transfer h ht)
  have e : v.compMultilinearMap ((diagonal R X W).compMultilinearMap T) = T := by
    ext x
    exact hv _
  rwa [e] at q

#print axioms unrestricted

end
end LayerCriterion.Approx
