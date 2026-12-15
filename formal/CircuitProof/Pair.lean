import CircuitProof.Shelf
import CircuitProof.Prune

/-! Building two independent derived systems, with orientations as specified. -/
open MarkedComplexity MarkedComplexity.Deduction
open Finset
namespace CircuitProof
noncomputable section
open scoped Classical

variable {O D E H : Datum} {a : Track O D} {γ : Track D E}

variable {C J : Type} [Fintype C] [Fintype J] {X : Type} {B : J → X → F}
  {M : Set J} {f : J → C} {b : J → Bool}

def turning (D E : Datum) : (split E D).I ↪ (split D E).I :=
  ⟨Sum.swap,by intro i j e; simpa using congrArg Sum.swap e⟩

lemma turn (z : D.X) (t : E.X) : Proves (route (D := split D E)
    (E := split E D) (turning D E)) := by
  let ty : ∀ j, (split E D).W j = (split D E).W (turning D E j) := by
    rintro (_|_) <;> rfl
  apply Proves.morph
  refine select (turning D E) (t,z) Prod.swap ty ?_ ?_
  · rintro (_|_) x <;> rfl
  · intro i h
    exact (h ⟨Sum.swap i,by simp [turning]⟩).elim

def roll (D : Datum) : (split D D).I ↪ (join D ∅).I where
  toFun := Sum.elim (fun i ↦ (false,⟨i,by simp⟩)) (fun i ↦ (true,⟨i,by simp⟩))
  inj' := by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (congrArg (fun z ↦ z.2.val) e)
    · exact (Bool.false_ne_true (congrArg (fun z ↦ z.1) e)).elim
    · exact (Bool.false_ne_true (congrArg (fun z ↦ z.1) e.symm)).elim
    · exact congrArg Sum.inr (congrArg (fun z ↦ z.2.val) e)

def pairTag (a : Track O D) (d : Track O E) : Track O (split D E)
  | .inl j, c, p => a j c p
  | .inr j, c, p => d j c p

lemma sources (C : Type) [Fintype C] :
    Proves (pairTag (paint (id : C → C) (fun _ ↦ false))
      (paint (id : C → C) (fun _ ↦ true))) := by
  let D := circ C
  let o : D.X := ⟨fun _ ↦ 0,by simp⟩
  let ty : ∀ j, (split D D).W j = (join D ∅).W (roll D j) := by rintro (_|_) <;> rfl
  have m : Morph (join D ∅) (split D D) (route (roll D)) := by
    refine select (roll D) (o,o) (fun x ↦ ⟨x,by simp⟩) ty ?_ ?_
    · rintro (_|_) x <;> rfl
    · rintro ⟨b,i⟩ h
      cases b
      · exact (h ⟨Sum.inl i.val,rfl⟩).elim
      · exact (h ⟨Sum.inr i.val,rfl⟩).elim
  apply ((Proves.cs D ∅).trans (.morph m)).forget
  rintro (i|i) _ _ ⟨rfl,rfl⟩
  · exact ⟨roll D (.inl i),false,false,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩
  · exact ⟨roll D (.inr i),true,false,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩

theorem paired_proof {c : Track (circ C) D} {d : Track (circ C) E}
    (h : Proves c) (k : Proves d) (z : D.X) (t : E.X) :
    Proves (pairTag c d) := by
  let o : (circ C).X := ⟨fun _ ↦ 0,by simp⟩
  have p := ((sources C).trans (shelve k t o)).trans (turn t o)
  have q := shelve ((oriented C true).trans h) z t
  apply (p.trans q).forget
  rintro (i|i) j b r
  · refine ⟨.inl j,true,true ^^ b,?_,⟨j,true,b,⟨rfl,rfl⟩,r,rfl⟩,by cases b <;> rfl⟩
    exact ⟨.inr j,true,false,
      ⟨.inr j,true,false,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩,⟨rfl,rfl⟩,rfl⟩
  · refine ⟨.inr i,b,false,?_,⟨rfl,rfl⟩,(Bool.xor_false _).symm⟩
    exact ⟨.inl i,b,false,⟨.inl j,false,b,⟨rfl,rfl⟩,r,(Bool.false_xor b).symm⟩,
      ⟨rfl,rfl⟩,(Bool.xor_false _).symm⟩

end
end CircuitProof
