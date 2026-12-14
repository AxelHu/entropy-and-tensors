import LayerCriterion.Approximation

/-! Descent into a reduced power over the directed set of finite sketches. -/
namespace LayerCriterion.Approx
open Submodule Finset Filter
noncomputable section
variable {R : Type*} [CommRing R]
variable {ι : Type*} {X A : ι → Type*} {W : Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [AddCommGroup W] [Module R W]
variable {f : ∀ i, X i →ₗ[R] A i} {T : MultilinearMap R X W}

abbrev Net (R : Type*) {ι : Type*} (X : ι → Type*) (W : Type*) :=
  Filter.Germ (Filter.atTop : Filter (Index R X)) W

def germ (R : Type*) {ι : Type*} (X : ι → Type*) (W : Type*) [CommRing R]
    [AddCommGroup W] [Module R W] : (Index R X → W) →ₗ[R] Net R X W where
  toFun u := Germ.ofFun u
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

def diagonal (R : Type*) {ι : Type*} (X : ι → Type*) (W : Type*) [CommRing R]
    [AddCommGroup W] [Module R W] : W →ₗ[R] Net R X W where
  toFun a := Germ.const a
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

abbrev Data (R : Type*) {ι : Type*} (X : ι → Type*) (W : Type*) [CommRing R]
    [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)] [AddCommGroup W] [Module R W] :=
  (s : Index R X) → MultilinearMap R (fun i => Model (s i)) W

def liftInputs (s : Index R X) (x : ∀ i, X i) := fun i => embed (s i) (x i)

lemma update [DecidableEq ι] (s : Index R X) (x : ∀ i, X i) (i : ι) (v : X i) :
    liftInputs s (Function.update x i v) =
      Function.update (liftInputs s x) i (embed (s i) v) :=
  funext (Function.apply_update (fun j => embed (s j)) x i v)

def combine (M : Data R X W) : MultilinearMap R X (Net R X W) where
  toFun x := germ R X W (fun s => M s (liftInputs s x))
  map_update_add' := by
    intro de x i a b
    rw [← map_add]
    apply Germ.coe_eq.mpr
    refine (present i (0 : R) a b).mono ?_
    intro s h
    simp only [Pi.add_apply,update,add _ h,MultilinearMap.map_update_add]
  map_update_smul' := by
    intro de x i r a
    rw [← map_smul]
    apply Germ.coe_eq.mpr
    refine (present i r a a).mono ?_
    intro s h
    simp only [Pi.smul_apply,update,scale _ h,MultilinearMap.map_update_smul]

lemma combine_slot (M : Data R X W) (i : ι)
    (h : ∀ (s : Index R X) (x : ∀ j, Model (s j)), view (s i) (f i) (x i) = 0 → M s x = 0) :
    combine M ∈ Slot _ f i := by
  intro x hx
  change germ R X W (fun s => M s (liftInputs s x)) = germ R X W 0
  apply Germ.coe_eq.mpr
  exact (seen i (x i)).mono fun s hs => h s (liftInputs s x) (gone (s i) (f i) hs hx)

end
end LayerCriterion.Approx
