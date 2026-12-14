import LayerCriterion.Layers

/-! Embed a system of channels into one repeated product channel. -/
namespace LayerCriterion
open Submodule Finset
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}

variable {ι : Type*} {X A : ι → Type*} {W : Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [AddCommGroup W] [Module R W]
variable (f : ∀ i, X i →ₗ[R] A i)

def common : ((i : ι) → X i) →ₗ[R] ((i : ι) → A i) :=
  LinearMap.pi (fun i => (f i).comp (LinearMap.proj i))

lemma onto (h : ∀ i, Function.Surjective (f i)) : Function.Surjective (common f) := by
  intro x
  choose y hy using fun i => h i (x i)
  exact ⟨y,funext hy⟩

lemma common_layer {T : MultilinearMap R X W} (hT : Layer f T) :
    Layer (fun _ : ι => common f) (T.compLinearMap (fun i => LinearMap.proj i)) := by
  intro r x hx
  exact hT _ _ fun i => congrFun (hx i) i

lemma restrict_slices [DecidableEq ι]
    {U : MultilinearMap R (fun _ : ι => (i : ι) → X i) W}
    (hU : U ∈ Slices W (fun _ => common f)) :
    U.compLinearMap (fun i => LinearMap.single R X i) ∈ Slices W f := by
  apply Submodule.iSup_induction (Slot W (fun _ : ι => common f))
    (motive := fun V => V.compLinearMap (fun i => LinearMap.single R X i) ∈ Slices W f) hU
  · intro i T h
    apply mem_iSup_of_mem (p := Slot W f) i
    intro x hx
    apply h
    ext j
    change f j ((LinearMap.single R X i (x i)) j) = 0
    by_cases hj : j = i
    · subst j
      simpa using hx
    · simp [hj]
  · exact (Slices W f).zero_mem
  · intro P Q hp hq
    exact (Slices W f).add_mem hp hq

lemma diagonal {T : MultilinearMap R X W}
    (h : T.compLinearMap (fun i => LinearMap.proj i) ∈ Slices W (fun _ => common f)) :
    T ∈ Slices W f := by
  classical
  have t := restrict_slices f h
  convert t using 1
  ext x
  simp [MultilinearMap.compLinearMap_apply]

end
end LayerCriterion
