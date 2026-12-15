import CircuitProof.Prune

/-! Self-gluing a circuit at one slot gives another circuit.  The new
copies arrive in opposite orientations. -/
open MarkedComplexity MarkedComplexity.Deduction
open Finset
namespace CircuitProof
noncomputable section
open scoped Classical

variable {O D E H : Datum} {a : Track O D} {γ : Track D E}

variable {C J : Type} [Fintype C] [Fintype J] {X : Type} {B : J → X → F}
  {M : Set J} {f : J → C} {b : J → Bool}

abbrev Wing (t : J) := Bool × {j : J // j ≠ t}

def wingColour (t : J) (f : J → C) (k : Wing t) := f k.2.val

def wingSign (t : J) (b : J → Bool) (k : Wing t) := b k.2.val ^^ k.1

def fill (t : J) (u : {j : J // j ≠ t} → F) : (circ J).X := by
  let a := fun j : J ↦ if e : j = t then ∑ i, u i else u ⟨j,e⟩
  refine ⟨a,?_⟩
  have eq : ∑ j, a j = (∑ j, if j = t then ∑ i, u i else 0) +
      ∑ j, if e : j = t then 0 else u ⟨j,e⟩ := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by by_cases h : j = t <;> simp [a,h]
  have rem : (∑ i, u i) = ∑ j, if e : j = t then 0 else u ⟨j,e⟩ := by
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective u _ ?_ ?_
    · intro j hj
      by_cases h : j = t
      · simp [h]
      · exact (hj ⟨⟨j,h⟩,rfl⟩).elim
    · intro i
      simp [i.property]
  rw [eq,← rem]
  simp [add_self]

lemma fill_put (t : J) (u : {j : J // j ≠ t} → F) :
    (fill t u).val t = ∑ i, u i := by simp [fill]

lemma fill_get (t : J) (u : {j : J // j ≠ t} → F) (i : {j : J // j ≠ t}) :
    (fill t u).val i.val = u i := by simp [fill,i.property]

def unfoldWing (t : J) (x : (circ (Wing t)).X) : (join (circ J) {t}).X := by
  refine ⟨(fill t (fun i ↦ x.val (false,i)),fill t (fun i ↦ x.val (true,i))),?_⟩
  intro i hi
  have ht : i = t := hi
  subst i
  change (fill t (fun i ↦ x.val (false,i))).val t = (fill t (fun i ↦ x.val (true,i))).val t
  rw [fill_put,fill_put]
  have h : ∑ j : Wing t, x.val j = 0 := x.property
  rw [Fintype.sum_prod_type,Fintype.sum_bool] at h
  exact add_left_cancel (h.trans (add_self _).symm)

theorem wing (p : Proves (paint f b)) (t : J) :
    Proves (paint (wingColour t f) (wingSign t b)) := by
  let D := join (circ J) {t}
  let R : Track D (circ (Wing t)) := fun i j q ↦ i = j ∧ q = false
  have h : Morph D (circ (Wing t)) R := by
    refine ⟨some,unfoldWing t,fun _ _ ↦ id,?_,?_,?_⟩
    · intro i j e x
      obtain rfl := Option.some.inj e
      rcases i with ⟨a,i⟩
      cases a
      · exact fill_get t (fun k ↦ x.val (false,k)) i
      · exact fill_get t (fun k ↦ x.val (true,k)) i
    · intro _ e
      contradiction
    · rintro i j _ ⟨rfl,rfl⟩
      exact ⟨rfl,rfl,fun _ e ↦ Option.some.inj e,rfl,rfl⟩
  apply ((p.trans (.cs (circ J) {t})).trans (.morph h)).forget
  rintro i _ _ ⟨rfl,rfl⟩
  exact ⟨i,wingSign t b i,false,⟨i.2.val,b i.2.val,i.1,⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl⟩,
    ⟨rfl,rfl⟩,(Bool.xor_false _).symm⟩

end
end CircuitProof
