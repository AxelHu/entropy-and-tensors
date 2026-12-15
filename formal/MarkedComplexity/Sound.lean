import MarkedComplexity.Syntax

namespace MarkedComplexity.Deduction
open Finset
noncomputable section
open scoped Classical

variable {D E H : Datum} {γ : Track D E} {n : ℕ} {A : Type} [AddCommGroup A]

theorem morph_sound (h : Morph D E γ) : Sound γ n A := by
  intro f hf
  let g : Test E n A := fun j z ↦
    ∑ i, if h.α i = some j then f i (h.σ j i ∘ z) else 0
  refine ⟨g, ?_, ?_⟩
  · intro x y
    rw [← sub_eq_zero, ← sum_sub_distrib]
    simp only [g, ← sum_sub_distrib]
    have eq := sub_eq_zero.mpr (hf (h.θ ∘ x) (h.θ ∘ y))
    rw [← sum_sub_distrib] at eq
    rw [sum_comm, ← eq]
    refine sum_congr rfl fun i _ ↦ ?_
    cases hh : h.α i with
    | none =>
      have he : D.r i ∘ (h.θ ∘ x) = D.r i ∘ (h.θ ∘ y) :=
        funext fun _ ↦ h.sink i hh _ _
      simp [he]
    | some j =>
      have he : ∀ z : Fin n → E.X, D.r i ∘ (h.θ ∘ z) = h.σ j i ∘ (E.r j ∘ z) :=
        fun z ↦ funext fun t ↦ h.hit i j hh (z t)
      rw [sum_eq_single j]
      · simp [he]
      · intro k _ hk
        simp [Ne.symm hk]
      · simp
  · intro j i p hji
    obtain ⟨rfl,hi,hu,e,he⟩ := h.respect _ _ _ hji
    refine ⟨e, fun z ↦ ?_⟩
    unfold g
    rw [sum_eq_single i]
    · simp [hi,he,sgn]
    · exact fun k _ hk ↦ if_neg (fun ha ↦ hk (hu _ ha))
    · simp

theorem cs_sound (D : Datum) (S : Set D.I) : Sound (tags D S) n A := by
  intro f hf
  let g : Test (join D S) n A := fun j z ↦ sgn j.1 (f j.2.val z)
  have hz : ∀ x : Fin n → (join D S).X, ∑ j, g j ((join D S).r j ∘ x) = 0 := by
    intro x
    let l : Fin n → D.X := fun t ↦ (x t).val.1
    let r : Fin n → D.X := fun t ↦ (x t).val.2
    have e := hf l r
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i ↦ i ∈ S),
        ← Fintype.sum_subtype_add_sum_subtype (fun i ↦ i ∈ S) (fun i ↦ f i (D.r i ∘ r))] at e
    have a : (∑ i : {i // i ∈ S}, f i.val (D.r i.val ∘ l)) =
        ∑ i : {i // i ∈ S}, f i.val (D.r i.val ∘ r) := by
      refine sum_congr rfl fun i _ ↦ congrArg _ ?_
      exact funext fun t ↦ (x t).property i i.property
    rw [a] at e
    have b := add_left_cancel e
    change ∑ j : Bool × {i : D.I // i ∉ S}, g j ((join D S).r j ∘ x) = 0
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    change (∑ i : {i // i ∉ S}, -f i.val (D.r i.val ∘ r)) +
      (∑ i : {i // i ∉ S}, f i.val (D.r i.val ∘ l)) = 0
    rw [sum_neg_distrib,b,neg_add_cancel]
  refine ⟨g,fun x y ↦ (hz x).trans (hz y).symm,?_⟩
  rintro j _ _ ⟨rfl,rfl⟩
  exact ⟨rfl,fun _ ↦ rfl⟩

theorem sound (h : Proves γ) (n : ℕ) (A : Type) [AddCommGroup A] : Sound γ n A := by
  induction h with
  | morph a => exact morph_sound a
  | cs d s => exact cs_sound d s
  | trans _ _ ih ik =>
    intro f hf
    obtain ⟨g,hg,rf⟩ := ih f hf
    obtain ⟨k,hk,rg⟩ := ik g hg
    refine ⟨k,hk,?_⟩
    rintro z i _ ⟨j,p,q,hp,hq,rfl⟩
    exact match_trans (rf j i p hp) (rg z j q hq)
  | forget _ sub ih =>
    intro f hf
    obtain ⟨g,hg,rf⟩ := ih f hf
    exact ⟨g,hg,fun j i p a ↦ rf j i p (sub j i p a)⟩

end
end MarkedComplexity.Deduction
