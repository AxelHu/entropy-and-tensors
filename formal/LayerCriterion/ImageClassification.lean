import LayerCriterion.Box

/-! Classifying the image of the tensor corner alone, without
assuming anything about the generators of the kernel. -/
namespace LayerCriterion
open Submodule Chase
noncomputable section
universe u

theorem image_classification (R : Type u) [CommRing R] :
    Arithmetic R ↔ ∀ a b : R, SplitImage (Box.q a b) := by
  constructor
  · intro h a b
    haveI := Box.finite a b
    exact split_image _ (arithmetical_split _ h (fun _ => (Box.box a b).mkQ_surjective))
  · intro h m hm a b
    by_contra e
    exact Box.fails a b m hm.isPrime (incomparable e)
      (slices_if_image _ (h a b) (Box.kills a b))

def RepeatedImage (R : Type u) [CommRing R] : Prop :=
  ∀ (X A : Type u) [AddCommGroup X] [Module R X] [AddCommGroup A] [Module R A]
    (p : X →ₗ[R] A), Function.Surjective p → SplitImage (fun _ : Bool => p)

theorem unrestricted_image (R : Type u) [CommRing R] :
    RepeatedImage R ↔ Arithmetic R ∧ Stops R := by
  constructor
  · intro h
    have hR : Arithmetic R := (image_classification R).mpr fun a b =>
      h _ _ _ (Box.box a b).mkQ_surjective
    refine ⟨hR,stops_of_transform ?_⟩
    apply slices_if_image _ (h _ _ _ projection_onto)
    rw [arbitrary_kernel _ hR]
    exact (layer_kernel _).mp transform_layer
  · rintro ⟨h,d⟩ X A _ _ _ _ f _
    exact split_image _ (arbitrary_split _ h d)

#print axioms image_classification
#print axioms unrestricted_image

end
end LayerCriterion
