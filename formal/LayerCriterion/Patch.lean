import LayerCriterion.Iterate
import LayerCriterion.Diagonal

/-! The layer criterion over an arithmetical ring. There is no finiteness
assumption on the sources or target. -/
namespace LayerCriterion
open Submodule Finset
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}

variable {ι D C W : Type*} [AddCommGroup D] [Module R D] [AddCommGroup C] [Module R C]
    [AddCommGroup W] [Module R W]
    {f : D →ₗ[R] C} {T : MultilinearMap R (fun _ : ι => D) W}

lemma same [Fintype ι] [Module.Finite R C]
    (h : (Module.FinitePresentation R C ∧ Arithmetic R) ∨ Profile.Test R) (sur : Function.Surjective f) (hT : Layer (fun _ => f) T) :
    T ∈ Slices W (fun _ => f) := by
  let I : Ideal R := (Slices W (fun _ => f)).comap (LinearMap.toSpanSingleton R _ T)
  have top : I = ⊤ := by
    by_contra ne
    obtain ⟨m,hm,le⟩ := Ideal.exists_le_maximal I ne
    obtain ⟨S,hS⟩ := Module.Finite.fg_top (R := R) (M := C)
    have q : (Module.FinitePresentation R C ∧ ChainAt m) ∨ Profile.Resolves m := by
      rcases h with ⟨e,h⟩|h
      · exact .inl ⟨e,h m hm⟩
      exact .inr (h m hm)
    obtain ⟨t,nt,ht⟩ := iterate hm.isPrime q sur hT S.card S hS rfl
    exact nt (le ht)
  have u := (Ideal.eq_top_iff_one I).mp top
  simpa [I] using u

section Family
variable {X A : ι → Type*}
    [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
    [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)]

theorem arithmetical_layer_criterion [Finite ι] [∀ i, Module.FinitePresentation R (A i)]
    (h : Arithmetic R) (g : ∀ i, X i →ₗ[R] A i)
    (sur : ∀ i, Function.Surjective (g i)) (P : MultilinearMap R X W) :
    Layer g P ↔ P ∈ Slices W g := by
  classical
  letI := Fintype.ofFinite ι
  exact ⟨fun hp => diagonal g (same (.inl ⟨inferInstance,h⟩) (onto g sur) (common_layer g hp)),layer_of_slices⟩

theorem generated_layer_criterion [Finite ι] [∀ i, Module.Finite R (A i)]
    (h : Profile.Test R) (g : ∀ i, X i →ₗ[R] A i)
    (sur : ∀ i, Function.Surjective (g i)) (P : MultilinearMap R X W) :
    Layer g P ↔ P ∈ Slices W g := by
  classical
  letI := Fintype.ofFinite ι
  exact ⟨fun hp => diagonal g (same (.inr h) (onto g sur) (common_layer g hp)),layer_of_slices⟩

end Family

end
end LayerCriterion
