import LayerCriterion.Germs

/-! The criterion after one fixed scalar-pure enlargement of the target. -/
namespace LayerCriterion.Approx
open Submodule Finset Filter
noncomputable section
variable {R : Type*} [CommRing R]
variable {ι : Type*} {X A : ι → Type*} {W : Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [AddCommGroup W] [Module R W]
variable {f : ∀ i, X i →ₗ[R] A i} {T : MultilinearMap R X W}

theorem transfer [Finite ι] (h : Arithmetic R) (ht : Layer f T) :
    (diagonal R X W).compMultilinearMap T ∈ Slices (Net R X W) f := by
  classical
  letI := Fintype.ofFinite ι
  choose M k e using full h ht
  have eq : (diagonal R X W).compMultilinearMap T =
      ∑ i, combine (fun s => M s i) := by
    ext x
    rw [MultilinearMap.sum_apply]
    change germ R X W (fun _ => T x) =
      ∑ i, germ R X W (fun s => M s i (liftInputs s x))
    rw [← map_sum]
    apply Germ.coe_eq.mpr
    have all : ∀ᶠ s : Index R X in atTop, ∀ i, x i ∈ labels (s i) :=
      eventually_all.mpr fun i => seen i (x i)
    refine all.mono ?_
    intro s a
    rw [Finset.sum_apply,← MultilinearMap.sum_apply,e s,MultilinearMap.compLinearMap_apply]
    exact congrArg T (funext fun i => (invert _ (a i)).symm)
  rw [eq]
  apply Submodule.sum_mem
  exact fun i _ => Submodule.mem_iSup_of_mem (p := Slot (Net R X W) f) i
    (combine_slot _ i (fun s => k s i))

end
end LayerCriterion.Approx
