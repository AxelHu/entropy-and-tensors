import LayerCriterion.SketchChannel
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.AtTopBot.Finset

/-! Solve every finite sketch exactly. -/
namespace LayerCriterion.Approx
open Submodule Finset Filter
noncomputable section
variable {R : Type*} [CommRing R]
variable {ι : Type*} {X A : ι → Type*} {W : Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [AddCommGroup W] [Module R W]
variable {f : ∀ i, X i →ₗ[R] A i} {T : MultilinearMap R X W}

abbrev Index (R : Type*) {ι : Type*} (X : ι → Type*) := (i : ι) → Sample R (X i)

lemma full [Fintype ι] (h : Arithmetic R) (ht : Layer f T) (s : Index R X) :
    ∃ M : ι → MultilinearMap R (fun i => Model (s i)) W,
      (∀ i, M i ∈ Slot W (fun j => view (s j) (f j)) i) ∧
      ∑ i, M i = T.compLinearMap (fun i => back (s i)) := by
  classical
  haveI : ∀ i, Module.FinitePresentation R (Model (s i) ⧸ ban (s i) (f i)) :=
    fun i => fp (s i) (f i)
  let p := fun i => view (s i) (f i)
  have sur : ∀ i, Function.Surjective (p i) := fun i => (ban _ _).mkQ_surjective
  let V := T.compLinearMap (fun i => back (s i))
  have good : Layer p V := by
    intro r x hx
    apply ht
    intro i
    rw [← map_smul, ← map_smul]
    exact faithful _ _ ((map_smul (p i) r (x i)).trans (hx i))
  have u := (arithmetical_layer_criterion h p sur V).mp good
  have q : V ∈ ⨆ i ∈ univ, Slot W p i := by simpa [Slices] using u
  obtain ⟨M,e⟩ := (mem_iSup_finset_iff_exists_sum _ _).mp q
  exact ⟨fun i => (M i).val,fun i => (M i).property,e⟩

omit [∀ i, Module R (X i)] [∀ i, AddCommGroup (X i)] [CommRing R] in
lemma present (i : ι) (a : R) (x y : X i) :
    ∀ᶠ s : Index R X in atTop, (a,x,y) ∈ s i := by
  classical
  let t : Index R X := Function.update (fun _ => ∅) i {(a,x,y)}
  refine (eventually_ge_atTop t).mono ?_
  intro s h
  exact h i (by simp [t])

lemma seen (i : ι) (x : X i) :
    ∀ᶠ s : Index R X in atTop, x ∈ labels (s i) := by
  classical
  refine (present i (0 : R) x x).mono ?_
  intro s h
  exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_image_of_mem _ h)))

end
end LayerCriterion.Approx
