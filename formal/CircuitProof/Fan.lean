import CircuitProof.Gate
import CircuitProof.Sparse

/-! A single elimination of a singleton matching realizes every signed
colouring, even those meeting all colours. -/
open MarkedComplexity MarkedComplexity.Deduction
open Finset
namespace CircuitProof
noncomputable section
open scoped Classical

variable {O D E H : Datum} {a : Track O D} {γ : Track D E}

variable {C J : Type} [Fintype C] [Fintype J] {X : Type} {B : J → X → F}
  {M : Set J} {f : J → C} {b : J → Bool}

theorem gate (P : Set J) (l r : Option J → C) (s t : Option J → Bool)
    (lp : Proves (paint l s)) (rp : Proves (paint r t))
    (hc : l none = r none) (hs : s none = t none)
    (left : ∀ j ∈ P, l (some j) = f j ∧ s (some j) = b j)
    (right : ∀ j ∉ P, r (some j) = f j ∧ t (some j) = !b j) :
    Extra (paint f b) := by
  have ok : Agree (Gate J) (paint l s) (paint r t) := by
    rintro ⟨i,hi⟩
    have h : i = none := hi
    subst i
    exact ⟨_,_,⟨rfl,rfl⟩,hc.symm,hs.symm⟩
  have w := Extra.eliminate (Gate J) ok (.ordinary lp) (.ordinary rp)
  apply (w.trans (.ordinary (.morph (joining P)))).forget
  rintro i _ _ ⟨rfl,rfl⟩
  refine ⟨picks P i,b i,false,?_,⟨rfl,rfl⟩,(Bool.xor_false _).symm⟩
  by_cases h : i ∈ P
  · rw [show picks P i = stopLeft i by simp [picks,h]]
    exact left _ h
  · rw [show picks P i = stopRight i by simp [picks,h]]
    exact right _ h

theorem extra_paint (size : 3 ≤ Fintype.card C) : Extra (paint f b) := by
  obtain ⟨u⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card C by omega)
  have large : 1 < #(univ.erase u) := by
    rw [card_erase_of_mem (mem_univ _),card_univ]
    omega
  obtain ⟨v,hv⟩ := card_pos.mp ((by decide : 0 < 1).trans large)
  obtain ⟨w,hw,hv'⟩ := exists_mem_ne large v
  have h₁ := (mem_erase.mp hv).1
  have h₂ := (mem_erase.mp hw).1
  let l (i : Option J) := i.elim w fun j ↦ if f j = u then w else f j
  let r (i : Option J) := i.elim w fun j ↦ if f j = u then u else w
  have lm : ¬Function.Surjective l := by
    intro onto
    obtain ⟨_|j,h⟩ := onto u
    · exact h₂ h
    · by_cases he : f j = u <;> simp [l,he,h₂] at h
  have rm : ¬Function.Surjective r := by
    intro onto
    obtain ⟨_|j,h⟩ := onto v
    · exact hv' h
    · by_cases he : f j = u <;> simp [r,he,hv',Ne.symm h₁] at h
  apply gate {j | f j ≠ u} l r (fun i ↦ i.elim false b)
    (fun i ↦ i.elim false (fun j ↦ !b j)) (sparse size lm) (sparse size rm) rfl rfl
  · intro j e
    exact ⟨if_neg e,rfl⟩
  · intro j e
    have he : f j = u := not_not.mp e
    simp [r,he]

end
end CircuitProof
