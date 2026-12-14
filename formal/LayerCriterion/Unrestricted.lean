import LayerCriterion.Classification
import LayerCriterion.Universal
import LayerCriterion.Retract
import LayerCriterion.Descending

/-! The two tiers of the scalar-layer criterion. For the unrestricted
tier even a repeated quotient in two inputs is decisive. -/
namespace LayerCriterion
open Submodule Chase
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}
open Jordan
universe u

def RepeatedTest (R : Type u) [CommRing R] : Prop :=
  ∀ (X A W : Type u) [AddCommGroup X] [Module R X] [AddCommGroup A] [Module R A]
    [AddCommGroup W] [Module R W] (p : X →ₗ[R] A), Function.Surjective p →
    ∀ T : MultilinearMap R (fun _ : Bool => X) W, Layer (fun _ => p) T →
      T ∈ Slices W (fun _ => p)

theorem unrestricted_classification (S : Type u) [CommRing S] :
    RepeatedTest S ↔ Arithmetic S ∧ Stops S := by
  constructor
  · intro h
    refine ⟨(layer_classification S).mpr ?_, stops_of_transform ?_⟩
    · intro a b n _ e
      exact h _ _ _ _ (block a b).mkQ_surjective _ e
    · exact h _ _ _ _ projection_onto _ transform_layer
  · rintro ⟨h,d⟩ X A W _ _ _ _ _ _ p _ T ht
    exact (Approx.unrestricted h d).mp ht

section Universal
variable {ι : Type*} {X A : ι → Type*} {W : Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]
    [AddCommGroup W] [Module R W]
variable (f : ∀ i, X i →ₗ[R] A i)

theorem arbitrary_split [Finite ι] (h : Arithmetic R) (d : Stops R) :
    SplitLayers f := by
  obtain ⟨k,hk⟩ := factored_net f h (gates f).mkQ (by rw [ker_mkQ])
  obtain ⟨r,hr⟩ := Approx.retract h d X ((PiTensorProduct R X) ⧸ gates f)
  refine ⟨r.comp k,LinearMap.ext fun z => ?_⟩
  rw [LinearMap.comp_assoc,hk,LinearMap.comp_apply,LinearMap.comp_apply,hr]

end Universal

#print axioms unrestricted_classification
#print axioms arbitrary_split

end
end LayerCriterion
