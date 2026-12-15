import CircuitProof.Token

/-! Routing distinct untouched slots and setting all excess ones to zero. -/
open MarkedComplexity MarkedComplexity.Deduction
open Finset
namespace CircuitProof
noncomputable section
open scoped Classical

variable {O D E H : Datum} {a : Track O D} {γ : Track D E}

def route (e : E.I ↪ D.I) : Track D E := fun j i p ↦ e j = i ∧ p = false

def select (e : E.I ↪ D.I) (z : E.X) (θ : E.X → D.X)
    (ty : ∀ j, E.W j = D.W (e j))
    (hit : ∀ j x, D.r (e j) (θ x) = cast (ty j) (E.r j x))
    (drop : ∀ i ∉ Set.range e, ∀ x y, D.r i (θ x) = D.r i (θ y)) :
    Morph D E (route e) where
  α := Function.extend e some (fun _ ↦ none)
  θ := θ
  σ j i v := if h : e j = i then cast ((ty j).trans (congrArg D.W h)) v else D.r i (θ z)
  hit i j h := by
    by_cases u : ∃ k, e k = i
    · obtain ⟨k,rfl⟩ := u
      rw [e.injective.extend_apply] at h
      obtain rfl := Option.some.inj h
      intro x
      simp [hit]
    · rw [Function.extend_apply' _ _ _ u] at h
      contradiction
  sink i h := by
    apply drop
    rintro ⟨k,rfl⟩
    rw [e.injective.extend_apply] at h
    contradiction
  respect j i p h := by
    obtain ⟨rfl,rfl⟩ := h
    refine ⟨rfl,e.injective.extend_apply _ _ j,?_,ty j,by funext; simp⟩
    intro k hk
    by_cases u : ∃ l, e l = k
    · obtain ⟨l,rfl⟩ := u
      rw [e.injective.extend_apply] at hk
      exact congrArg e (Option.some.inj hk)
    · rw [Function.extend_apply' _ _ _ u] at hk
      contradiction

end
end CircuitProof
