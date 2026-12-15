import LerayColours.Scale
import LerayColours.Terms

/-! The vanishing predicate is independent of the incidence convention. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

variable {P Q R : Family V} {f g : Co V k} {n m d : ℕ} {a : Arrow V k}

lemma Van.change [Fintype V] (h : Van a P n) (b : Arrow V k) : Van b P n := by
  obtain ⟨u,hu,he⟩ := Arrow.transport b a
  intro f cf df zf
  have hh (s : Finset V) (hs : (u*f) s ≠ 0) : f s ≠ 0 := by
    intro hn
    exact hs (by simp [hn])
  obtain ⟨g,cg,eg⟩ := h (u*f) (fun s hs => cf _ (hh s hs))
    (fun s hs => df _ (hh s hs)) (fun s hs => by rw [he,zf _ hs,mul_zero])
  let q := g / u
  have hq : u * q = g := by
    funext s
    exact mul_div_cancel₀ _ (hu s)
  refine ⟨q,fun s hs => cg s ?_,?_⟩
  · rw [← hq]
    exact mul_ne_zero (hu s) hs
  intro s hs
  apply mul_left_cancel₀ (hu s)
  rw [← he,hq,eg _ hs]
  rfl

lemma Bound.of_one [Fintype V] (a : Arrow V k) (h : ∀ n, d < n → Van a P n) :
    Bound k P d := fun b n hn => (h n hn).change b

end LerayColours
