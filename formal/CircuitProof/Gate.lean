import CircuitProof.Eliminate
import CircuitProof.Select
import CircuitProof.Circuit

/-! The geometry of a single Eliminate. Split a desired binary circuit
between two copies and glue at the parity of either part. -/
open MarkedComplexity MarkedComplexity.Deduction
open Finset
namespace CircuitProof
noncomputable section
open scoped Classical

variable {O D E H : Datum} {a : Track O D} {γ : Track D E}

variable {C J : Type} [Fintype C] [Fintype J] {X : Type} {B : J → X → F}
  {M : Set J} {f : J → C} {b : J → Bool}

abbrev Gate (J : Type) [Fintype J] : Links (circ (Option J)) (circ (Option J)) where
  L := {none}
  R := {none}
  pair := Equiv.refl _
  ty _ := rfl

def plus (x : J → F) : (circ (Option J)).X :=
  ⟨fun j ↦ j.elim (∑ i, x i) x,by rw [Fintype.sum_option]; exact add_self _⟩

def halves (P : Set J) (x : (circ J).X) : (spliceData (Gate J)).X := by
  let u (j : J) := if j ∈ P then x.val j else 0
  let v (j : J) := if j ∈ P then 0 else x.val j
  refine ⟨(plus u,plus v),?_⟩
  rintro ⟨i,hi⟩
  have h : i = none := hi
  subst i
  change ∑ j, u j = ∑ j, v j
  have e : (∑ j, u j) + (∑ j, v j) = 0 := by
    rw [← sum_add_distrib]
    exact (sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ P <;>
      simp [u,v,hj]).trans x.property
  exact add_right_cancel (e.trans (add_self _).symm)

def stopLeft (j : J) : (spliceData (Gate J)).I :=
  .inl ⟨some j,by simp⟩

def stopRight (j : J) : (spliceData (Gate J)).I :=
  .inr ⟨some j,by simp⟩

def picks (P : Set J) : J ↪ (spliceData (Gate J)).I where
  toFun j := if j ∈ P then stopLeft j else stopRight j
  inj' := by
    intro j k e
    by_cases hj : j ∈ P <;> by_cases hk : k ∈ P <;>
      simp [hj,hk,stopLeft,stopRight] at e <;> exact e

def joining (P : Set J) : Morph (spliceData (Gate J)) (circ J)
    (route (D := spliceData (Gate J)) (E := circ J) (picks P)) := by
  let D := spliceData (Gate J)
  have ty : ∀ i, F = D.W i := by rintro (_|_) <;> rfl
  have get : ∀ (i : D.I) (j : J), picks P j = i →
      ∀ x : (circ J).X, D.r i (halves P x) = cast (ty i) (x.val j) := by
    intro i j h x
    by_cases u : j ∈ P
    · have a : stopLeft j = i := by simpa [picks,u] using h
      clear h
      subst i
      change (if j ∈ P then x.val j else 0) = x.val j
      exact if_pos u
    · have a : stopRight j = i := by simpa [picks,u] using h
      clear h
      subst i
      change (if j ∈ P then 0 else x.val j) = x.val j
      exact if_neg u
  refine select (D := D) (E := circ J) (picks P) ⟨fun _ ↦ 0,by simp⟩ (halves P)
    (fun j ↦ ty (picks P j)) (fun j ↦ get _ j rfl) ?_
  · rintro (⟨_|j,hj⟩|⟨_|j,hj⟩) h x y
    · exact (hj rfl).elim
    · have u : j ∉ P := fun e ↦ h ⟨j,by simp [picks,e,stopLeft]⟩
      change (if j ∈ P then x.val j else 0) = if j ∈ P then y.val j else 0
      simp [u]
    · exact (hj rfl).elim
    · have u : j ∈ P := by
        by_contra e
        exact h ⟨j,by simp [picks,e,stopRight]⟩
      change (if j ∈ P then 0 else x.val j) = if j ∈ P then 0 else y.val j
      simp [u]

end
end CircuitProof
