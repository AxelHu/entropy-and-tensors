import LayerCriterion.Sketch

/-! Only the finitely many kernel observations actually used in the sample
are imposed on the model. -/
namespace LayerCriterion.Approx
open Submodule Finset
noncomputable section
variable {R X A : Type*} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup A] [Module R A]
variable (s : Sample R X)

lemma add {a : R} {x y : X} (h : (a,x,y) ∈ s) :
    embed s (x+y) = embed s x + embed s y := by
  rw [embed,embed,embed,← map_add, ← sub_eq_zero,← map_sub,mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact (le_sup_left : _ ≤ relations s) (subset_span ⟨(a,x,y),h,rfl⟩)

lemma scale {a : R} {x y : X} (h : (a,x,y) ∈ s) :
    embed s (a • x) = a • embed s x := by
  rw [embed,embed,← map_smul,← sub_eq_zero,← map_sub,mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact (le_sup_right : _ ≤ relations s) (subset_span ⟨(a,x,y),h,rfl⟩)

variable (f : X →ₗ[R] A)
def ban : Submodule R (Model s) :=
  span R (embed s '' {x | x ∈ labels s ∧ f x = 0})

abbrev view := (ban s f).mkQ

lemma fp : Module.FinitePresentation R (Model s ⧸ ban s f) := by
  haveI := finite s
  apply Module.finitePresentation_of_surjective _ (ban s f).mkQ_surjective
  rw [ker_mkQ]
  apply fg_span
  exact ((labels s).finite_toSet.subset (fun _ h => h.1)).image _

lemma invert {x : X} (h : x ∈ labels s) : back s (embed s x) = x := eval _ h

lemma gone {x : X} (h : x ∈ labels s) (hx : f x = 0) :
    view s f (embed s x) = 0 := by
  rw [view,mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact subset_span ⟨x,⟨h,hx⟩,rfl⟩

lemma faithful {v : Model s} (h : view s f v = 0) : f (back s v) = 0 := by
  rw [view,mkQ_apply,Submodule.Quotient.mk_eq_zero] at h
  have e : ban s f ≤ (f.comp (back s)).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,⟨hx,hf⟩,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,LinearMap.comp_apply,invert s hx,hf]
  exact e h

end
end LayerCriterion.Approx
