import LayerCriterion.Alternation
import LayerCriterion.ImageClassification

/-! A rank-two classification when the quotient modules are only
finitely generated; there is no bound on the number of relations. -/
namespace LayerCriterion
open Submodule PiTensorProduct
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}
variable {ι : Type*} {X A : ι → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]

theorem generated_split [Finite ι] [∀ i, Module.Finite R (A i)]
    (h : Profile.Test R) (f : ∀ i, X i →ₗ[R] A i) (sur : ∀ i, Function.Surjective (f i)) :
    SplitLayers f := by
  let T := lift.symm (gates f).mkQ
  have e : lift T = (gates f).mkQ := LinearEquiv.apply_symm_apply _ _
  have p : Layer f T := (layer_kernel f).mpr (by rw [e,ker_mkQ])
  obtain ⟨d,hd⟩ := slices_factor f ((generated_layer_criterion h f sur T).mp p)
  exact ⟨d,hd.trans e⟩

open Profile

theorem finite_type_image (S : Type*) [CommRing S] :
    Test S ↔ ∀ U : Submodule S (S × S), SplitImage (p U) := by
  constructor
  · intro h U
    exact split_image _ (generated_split h _ fun _ => U.mkQ_surjective)
  · intro h m hm
    exact resolves_of_image hm.isPrime h

theorem finite_type_layers (S : Type*) [CommRing S] :
    Test S ↔ ∀ U : Submodule S (S × S), SplitLayers (p U) := by
  constructor
  · intro h U
    exact generated_split h _ fun _ => U.mkQ_surjective
  · intro h
    exact (finite_type_image S).mpr fun U => split_image _ (h U)

theorem unrestricted_finite_type (S : Type*) [CommRing S] (h : Arithmetic S)
    (d : Chase.Stops S) : Test S :=
  (finite_type_layers S).mpr fun _ => arbitrary_split _ h d

theorem noetherian [IsNoetherianRing R] :
    Test R ↔ Arithmetic R := by
  refine ⟨arithmetic,fun h => (finite_type_layers R).mpr ?_⟩
  intro U
  haveI : Module.FinitePresentation R (M U) :=
    Module.finitePresentation_of_surjective _ U.mkQ_surjective (by
      rw [ker_mkQ];exact isNoetherian_def.mp inferInstance _)
  exact arithmetical_split _ h (fun _ => U.mkQ_surjective)

#print axioms generated_layer_criterion
#print axioms generated_split
#print axioms finite_type_image
#print axioms finite_type_layers
#print axioms noetherian

end
end LayerCriterion
