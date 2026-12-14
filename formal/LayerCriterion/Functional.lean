import LayerCriterion.Primitive
import LayerCriterion.Reduction

/-! A functional modulo the annihilator, nonzero on a chosen
generator modulo the given maximal ideal. -/
namespace LayerCriterion
open Submodule Finset
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}
variable {A : Type*} [AddCommGroup A] [Module R A]

structure Lift (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] where
  val : A → R
  add : ∀ x y, val (x+y) - (val x + val y) ∈ Module.annihilator R A
  smul : ∀ (a : R) x, val (a • x) - a * val x ∈ Module.annihilator R A

lemma functional (hm : m.IsPrime)
    (h : (Module.FinitePresentation R A ∧ ChainAt m) ∨ Profile.Resolves m)
    (S : Finset A) (ne : S.Nonempty) (gen : span R (S : Set A) = ⊤) :
    ∃ (L : Lift R A) (v : A), v ∈ S ∧ ∃ s ∉ m, L.val v - s ∈ Module.annihilator R A := by
  classical
  let π : (S → R) →ₗ[R] A := Fintype.linearCombination R (fun i => i.val)
  have sur : Function.Surjective π := by
    apply LinearMap.range_eq_top.mp
    have r : Set.range (fun i : S => i.val) = (S : Set A) := by ext; simp
    unfold π
    rw [Fintype.range_linearCombination, r, gen]
  haveI : Nonempty (↥S) := ne.to_subtype
  have pick : ∃ l : (S → R) →ₗ[R] R, (∃ x, Supported univ x ∧ l x ∉ m) ∧
      ∀ x ∈ π.ker, ∀ w, Supported univ w → l x • w ∈ π.ker := by
    rcases h with ⟨e,h⟩|h
    · haveI := e
      exact primitive hm h univ univ_nonempty π.ker
        (Module.FinitePresentation.fg_ker π sur) (by simp [Supported])
    · exact Profile.primitive hm h univ univ_nonempty π.ker (by simp [Supported])
  obtain ⟨l,⟨z,_,nz⟩,full⟩ := pick
  have ann (x : S → R) (e : π x = 0) : l x ∈ Module.annihilator R A := by
    rw [Module.mem_annihilator]
    intro a
    obtain ⟨w,rfl⟩ := sur a
    rw [← map_smul]
    exact full x e w (by simp [Supported])
  choose f hf using sur
  have add (x y : A) : l (f (x+y)) - (l (f x)+l (f y)) ∈ Module.annihilator R A := by
    rw [← map_add, ← map_sub];apply ann; simp [hf]
  have smul (a : R) (x : A) : l (f (a • x)) - a*l (f x) ∈ Module.annihilator R A := by
    rw [← smul_eq_mul, ← map_smul, ← map_sub];apply ann; simp [hf]
  let L : Lift R A := ⟨fun x => l (f x),add,smul⟩
  have ex : ∃ i : S, l (Pi.single i 1) ∉ m := by
    by_contra! a
    apply nz
    have e : z = ∑ i : S, z i • (Pi.single i 1 : S → R) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [e,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    exact m.smul_mem _ (a i)
  obtain ⟨i,hi⟩ := ex
  refine ⟨L,i.val,i.property,_,hi,?_⟩
  change l (f i.val) - _ ∈ _
  rw [← map_sub]
  apply ann
  rw [map_sub,hf]
  simp [π,Fintype.linearCombination_apply,Pi.single_apply]

end
end LayerCriterion
