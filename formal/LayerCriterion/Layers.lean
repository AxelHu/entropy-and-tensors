import LayerCriterion.Functional
import Mathlib.LinearAlgebra.Multilinear.Basic

/-! Scalar layer tests and maps that descend in an indicated position. -/
namespace LayerCriterion
open Submodule Finset
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}

variable {ι : Type*} {X A : ι → Type*} {W : Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [AddCommGroup W] [Module R W]

def Layer (f : ∀ i, X i →ₗ[R] A i) (T : MultilinearMap R X W) : Prop :=
  ∀ (r : R) x, (∀ i, r • f i (x i) = 0) → r • T x = 0

def Slot (W : Type*) [AddCommGroup W] [Module R W] (f : ∀ i, X i →ₗ[R] A i) (i : ι) :
    Submodule R (MultilinearMap R X W) where
  carrier := {T | ∀ x, f i (x i) = 0 → T x = 0}
  zero_mem' := by intro x _; rfl
  add_mem' {T U} ht hu := by
    intro x h
    rw [MultilinearMap.add_apply, ht x h, hu x h, add_zero]
  smul_mem' r T ht := by
    intro x h
    rw [MultilinearMap.smul_apply, ht x h,smul_zero]

def Slices (W : Type*) [AddCommGroup W] [Module R W] (f : ∀ i, X i →ₗ[R] A i) :
    Submodule R (MultilinearMap R X W) := ⨆ i, Slot W f i

lemma layer_of_slices {f : ∀ i, X i →ₗ[R] A i} {T : MultilinearMap R X W}
    (hT : T ∈ Slices W f) : Layer f T := by
  classical
  apply Submodule.iSup_induction (Slot W f) (motive := Layer f) hT
  · intro i S h r x hx
    have t := h (Function.update x i (r • x i)) (by rw [Function.update_self,map_smul,hx])
    rwa [S.map_update_smul,Function.update_eq_self] at t
  · intro r x _
    simp
  · intro S T hs ht r x hx
    rw [MultilinearMap.add_apply,smul_add,hs r x hx,ht r x hx,add_zero]

lemma slices_le {B : ι → Type*} [∀ i, AddCommGroup (B i)] [∀ i, Module R (B i)]
    {f : ∀ i, X i →ₗ[R] A i} {g : ∀ i, X i →ₗ[R] B i}
    (h : ∀ i x, f i x = 0 → g i x = 0) : Slices W g ≤ Slices W f := by
  exact iSup_mono fun i _ ht x hx => ht x (h i _ hx)

lemma layer_ann {D C : Type*} [AddCommGroup D] [Module R D] [AddCommGroup C] [Module R C]
    {f : D →ₗ[R] C} {T : MultilinearMap R (fun _ : ι => D) W}
    (hT : Layer (fun _ => f) T) (x : ι → D)
    {a b : R} (h : a-b ∈ Module.annihilator R C) : a • T x = b • T x := by
  rw [← sub_eq_zero, ← sub_smul]
  exact hT _ x fun _ => Module.mem_annihilator.mp h _

end
end LayerCriterion
