import CircuitProof.Cut

/-! Relabelling, sign reversal and deletion at zero. -/
open MarkedComplexity MarkedComplexity.Deduction
open Finset
namespace CircuitProof
noncomputable section
open scoped Classical

variable {O D E H : Datum} {a : Track O D} {γ : Track D E}

variable {C J : Type} [Fintype C] [Fintype J] {X : Type} {B : J → X → F}
  {M : Set J} {f : J → C} {b : J → Bool}

variable {I : Type} [Fintype I]

def extend (e : J ↪ I) (x : (circ J).X) : (circ I).X := by
  refine ⟨Function.extend e x.val (fun _ ↦ 0),?_⟩
  refine Eq.trans (Fintype.sum_of_injective e e.injective x.val _ ?_ ?_).symm x.property
  · exact fun i h ↦ Function.extend_apply' _ _ _ h
  · exact fun j ↦ (e.injective.extend_apply _ _ j).symm

def trim (e : J ↪ I) : Morph (circ I) (circ J) (paint e (fun _ ↦ false)) where
  α := Function.extend e some (fun _ ↦ none)
  θ := extend e
  σ _ _ := id
  hit i j h := by
    by_cases u : ∃ k, e k = i
    · obtain ⟨k,rfl⟩ := u
      rw [e.injective.extend_apply] at h
      obtain rfl := Option.some.inj h
      exact fun x ↦ e.injective.extend_apply x.val (fun _ ↦ (0:F)) k
    · rw [Function.extend_apply' _ _ _ u] at h
      contradiction
  sink i h := by
    have u : ¬ ∃ k, e k = i := by
      rintro ⟨k,rfl⟩
      rw [e.injective.extend_apply] at h
      contradiction
    exact fun x y ↦ (Function.extend_apply' x.val (fun _ ↦ (0:F)) i u).trans
      (Function.extend_apply' y.val (fun _ ↦ (0:F)) i u).symm
  respect j i p h := by
    obtain ⟨rfl,rfl⟩ := h
    refine ⟨rfl,e.injective.extend_apply _ _ j,?_,rfl,rfl⟩
    intro k hk
    by_cases u : ∃ l, e l = k
    · obtain ⟨l,rfl⟩ := u
      rw [e.injective.extend_apply] at hk
      exact congrArg e (Option.some.inj hk)
    · rw [Function.extend_apply' _ _ _ u] at hk
      contradiction

theorem prune {g : I → C} {a' : I → Bool} (h : Proves (paint g a')) (e : J ↪ I)
    (ef : ∀ j, g (e j) = f j) (eb : ∀ j, a' (e j) = b j) :
    Proves (paint f b) := by
  apply (h.trans (.morph (trim e))).forget
  rintro j _ _ ⟨rfl,rfl⟩
  exact ⟨e j,b j,false,⟨ef _,eb _⟩,⟨rfl,rfl⟩,(Bool.xor_false _).symm⟩

theorem oriented (C : Type) [Fintype C] (p : Bool) :
    Proves (paint (id : C → C) (fun _ ↦ p)) := by
  let D := circ C
  let E := join D ∅
  let e : Track E D := fun j i q ↦ i.1 = p ∧ i.2.val = j ∧ q = false
  let o : D.X := ⟨fun _ ↦ 0,by simp⟩
  have em : Morph E D e := by
    refine ⟨fun i ↦ if i.1 = p then some i.2.val else none,
      fun x ↦ ⟨(if p then o else x,if p then x else o),by simp⟩,
      fun _ _ ↦ id,?_,?_,?_⟩
    · rintro ⟨q,i⟩ j h x
      cases p <;> cases q <;> simp_all [D,E,join,circ]
    · rintro ⟨q,i⟩ h x y
      cases p <;> cases q <;> simp_all [D,E,join,circ]
    · rintro j i q ⟨hp,hi,rfl⟩
      refine ⟨rfl,by simp [hp,hi],?_,rfl,rfl⟩
      intro k hk
      dsimp only at hk
      split at hk
      · next u =>
        exact Prod.ext (u.trans hp.symm)
          (Subtype.ext ((Option.some.inj hk).trans hi.symm))
      · contradiction
  apply ((Proves.cs D ∅).trans (.morph em)).forget
  rintro j _ _ ⟨rfl,rfl⟩
  exact ⟨(p,⟨j,by simp⟩),p,false,⟨rfl,rfl⟩,⟨rfl,rfl,rfl⟩,(Bool.xor_false _).symm⟩

theorem permute (ef : Function.Injective f) (eb : ∃ r, ∀ j, b j = r) :
    Proves (paint f b) := by
  obtain ⟨r,hr⟩ := eb
  exact prune (oriented C r) ⟨f,ef⟩ (fun _ ↦ rfl) fun j ↦ (hr j).symm

end
end CircuitProof
