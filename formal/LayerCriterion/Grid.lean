import LayerCriterion.CountableSupport

/-! A cell outside countable exceptional sets attached to rows and columns. -/
namespace LayerCriterion.Chase
open Finset Function
noncomputable section
variable {R : Type*} [CommRing R] {I J : Type*}

abbrev Board := Set (Set ℕ × ℕ)

lemma escapes (r c : Board → Set Board) (hr : ∀ i, (r i).Countable)
    (hc : ∀ j, (c j).Countable) : ∃ i j, j ∉ r i ∧ i ∉ c j := by
  let seed : Set ℕ → Board := fun a => {(a,0)}
  have hi : Injective seed := by
    intro a b h
    simpa [seed] using h
  choose f hf using fun i => ((hr i).insert ∅).exists_eq_range (Set.insert_nonempty _ _)
  let g := fun z : Set ℕ × ℕ => f (seed z.1) z.2
  obtain ⟨j,hj⟩ := not_forall.mp (Function.cantor_surjective g)
  have l : (seed ⁻¹' c j).Countable := (hc j).preimage hi
  obtain ⟨d,hd⟩ := (l.insert ∅).exists_eq_range (Set.insert_nonempty _ _)
  obtain ⟨a,ha⟩ := not_forall.mp (Function.cantor_surjective d)
  refine ⟨seed a,j,?_,?_⟩
  · intro h
    have m : j ∈ insert ∅ (r (seed a)) := .inr h
    rw [hf] at m
    obtain ⟨k,hk⟩ := m
    exact hj ⟨(a,k),hk⟩
  · intro h
    apply ha
    change a ∈ Set.range d
    rw [← hd]
    exact .inr h

end
end LayerCriterion.Chase
