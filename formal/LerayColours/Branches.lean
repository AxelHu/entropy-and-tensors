import LerayColours.Star

/-! A principal centre kills all cross-terms between different branches. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

variable {P Q R : Family V} {f g : Co V k} {n m d : ℕ} {a : Arrow V k}

variable {W : Type*}

def branch (A : Finset V) (E : W → Finset V) (I : Finset W) : Family V :=
  {s | A ⊆ s ∨ ∃ i ∈ I, E i ⊆ s}

omit [DecidableEq V] in
lemma branch_upper (A : Finset V) (E : W → Finset V) (I : Finset W) :
    Upper (branch A E I) := by
  intro s t e hs
  rcases hs with h|⟨i,hi,h⟩
  · exact .inl (h.trans e)
  exact .inr ⟨i,hi,h.trans e⟩

lemma star_bound (k : Type*) [Field k] (A : Finset V) (E : W → Finset V)
    (I : Finset W) (ha : #A ≤ d) (he : ∀ i, #(E i) ≤ d)
    (hs : ∀ i, #(A ∪ E i) ≤ d+1) (hd : ∀ i j, i ≠ j → A ⊆ E i ∪ E j) :
    Regular k (branch A E I) d := by
  induction I using Finset.induction_on with
  | empty =>
    rw [show branch A E ∅ = principal A by ext; simp [branch,principal]]
    exact principal_reg k ha
  | @insert i I hi ih =>
    have hu : branch A E (insert i I) = branch A E I ∪ principal (E i) := by
      ext; simp [branch,principal,or_comm,or_left_comm]
    have ht : principal (E i) ∩ branch A E I = principal (A ∪ E i) := by
      ext s
      constructor
      · rintro ⟨h,h'|⟨j,hj,h'⟩⟩
        · exact union_subset h' h
        have hne : i ≠ j := by rintro rfl; contradiction
        exact union_subset ((hd _ _ hne).trans (union_subset h h')) h
      intro h
      exact ⟨Subset.trans subset_union_right h,.inl (Subset.trans subset_union_left h)⟩
    rw [hu]
    exact Regular.unite (branch_upper _ _ _) (principal_upper _) ih (principal_reg k (he i))
      (by rw [ht]; exact principal_reg k (hs i))

#print axioms star_bound

end LerayColours
