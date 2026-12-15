import CircuitProof.Pump

/-! The onto case is rigid; all other colourings are free. -/
open MarkedComplexity MarkedComplexity.Deduction
open Finset
namespace CircuitProof
noncomputable section
open scoped Classical

variable {O D E H : Datum} {a : Track O D} {γ : Track D E}

variable {C J : Type} [Fintype C] [Fintype J] {X : Type} {B : J → X → F}
  {M : Set J} {f : J → C} {b : J → Bool}

theorem sparse (size : 3 ≤ Fintype.card C) (miss : ¬ Function.Surjective f) :
    Proves (paint f b) := by
  unfold Function.Surjective at miss
  push Not at miss
  obtain ⟨m,hm⟩ := miss
  obtain ⟨I,fin,g,p,w,s⟩ := stock m size (Fintype.card J)
  letI : Fintype I := fin
  have grab : ∀ c, c ≠ m → ∀ r : Bool, Nonempty (J ↪ {i : I // g i = c ∧ p i = r}) :=
    fun c hc r ↦ Function.Embedding.nonempty_of_card_le
      ((Nat.le_succ _).trans (s _ hc r))
  let a (c : C) (hc : c ≠ m) (r : Bool) := Classical.choice (grab c hc r)
  let e (j : J) := (a (f j) (hm j) (b j) j).val
  have hf : ∀ j, g (e j) = f j := fun j ↦ (a _ (hm j) _ j).property.1
  have hb : ∀ j, p (e j) = b j := fun j ↦ (a _ (hm j) _ j).property.2
  have hinj : Function.Injective e := by
    intro j k eq
    have he := (hf j).symm.trans ((congrArg g eq).trans (hf k))
    have hn := (hb j).symm.trans ((congrArg p eq).trans (hb k))
    apply (a (f k) (hm k) (b k)).injective
    apply Subtype.ext
    unfold e at eq
    have ee : ∀ c (hc : c ≠ m) r, c = f k → r = b k →
        (a c hc r j).val = (a (f k) (hm k) (b k) j).val := by
      rintro _ _ _ rfl rfl
      rfl
    exact (ee _ (hm j) _ he hn).symm.trans eq
  exact prune w ⟨e,hinj⟩ hf hb

theorem circuits_iff (size : 3 ≤ Fintype.card C) :
    Proves (paint f b) ↔
      (Function.Surjective f → Function.Injective f ∧ ∀ j k, b j = b k) := by
  refine ⟨fun h onto ↦ necessary onto h,fun h ↦ ?_⟩
  by_cases onto : Function.Surjective f
  · obtain ⟨hinj,one⟩ := h onto
    apply permute hinj
    by_cases ne : Nonempty J
    · obtain ⟨j⟩ := ne
      exact ⟨b j,fun i ↦ one i j⟩
    · exact ⟨false,fun j ↦ (ne ⟨j⟩).elim⟩
  · exact sparse size onto

end
end CircuitProof
