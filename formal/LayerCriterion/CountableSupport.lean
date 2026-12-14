import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Set.Countable
import Mathlib.Tactic.Push

/-! A small substitute for a full product: countable supports are enough. -/
namespace LayerCriterion.Chase
open Finset Function
noncomputable section
variable {R : Type*} [CommRing R] {I J : Type*}

def countable (R I : Type*) [CommRing R] : Submodule R (I → R) where
  carrier := {x | (support x).Countable}
  add_mem' {x y} h k := (Set.Countable.union h k).mono (support_add x y)
  zero_mem' := by change (support (0 : I → R)).Countable; simp
  smul_mem' r x h := by
    apply Set.Countable.mono _ h
    intro i hi
    contrapose! hi
    simp only [mem_support, not_not] at hi ⊢
    rw [Pi.smul_apply,hi,smul_zero]

abbrev Space (R I : Type*) [CommRing R] := ↥(countable R I)

def unit (R : Type*) [CommRing R] (i : I) : Space R I := by
  classical
  refine ⟨Pi.single i 1, ?_⟩
  apply (Set.countable_singleton i).mono
  intro j hj
  by_contra n
  exact hj (Pi.single_eq_of_ne n _)

lemma unit_at [DecidableEq I] (i j : I) :
    (unit R i).val j = if j = i then 1 else 0 := by
  simp [unit,Pi.single_apply]

lemma divisible {x : Space R I} {a : R} (h : ∀ i, a ∣ x.val i) :
    ∃ y : Space R I, x = a • y := by
  classical
  choose f hf using h
  let z := fun i => if x.val i = 0 then 0 else f i
  have q : z ∈ countable R I := by
    apply Set.Countable.mono _ x.property
    intro i hi
    exact fun e => hi (if_pos e)
  refine ⟨⟨z,q⟩, ?_⟩
  ext i
  change x.val i = a*z i
  by_cases hz : x.val i = 0
  · simp [z,hz]
  · simpa only [z,if_neg hz] using hf i

end
end LayerCriterion.Chase
