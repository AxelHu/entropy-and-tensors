import CommutingGraph.Telescope

/-! The commuting-label probability. Outside a proper subgroup some mass is always lost. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

variable {V : Type*} [DecidableEq V]

variable {N J : Subgroup H} {E : Finset (V × V)} {f : V → H} {i j : V}

def Covered (E : Finset (V × V)) := ∀ i, ∃ j, i ≠ j ∧ adj E i j

omit [Fintype H] [DecidableEq V] in
lemma holds_adj (h : holds N E f) (he : adj E i j) : ⁅f i,f j⁆ ∈ N := by
  rcases he with he|he
  · exact h (i,j) he
  exact swapped (h (j,i) he)

omit [DecidableEq V] in
lemma exact_weight (J N : Subgroup H) (E : Finset (V × V)) (f : V → H) :
    weight J N E ∅ f = if inside J f ∧ holds ⊥ E f then 1 else 0 := by
  simp [weight,valid,holds]

omit [DecidableEq V] in
lemma global_weight (E : Finset (V × V)) (f : V → H) :
    weight ⊤ ⊥ E ∅ f = if holds ⊥ E f then 1 else 0 := by
  simp [exact_weight,inside]

omit [DecidableEq V] in
lemma loss_eq (J N : Subgroup H) (E : Finset (V × V)) (f : V → H) :
    weight ⊤ ⊥ E ∅ f - weight J N E ∅ f =
    if holds ⊥ E f ∧ ¬inside J f then 1 else 0 := by
  rw [global_weight,exact_weight]
  by_cases a : inside J f <;> by_cases b : holds ⊥ E f <;> simp [a,b]

variable [Fintype V]

def density (H : Type*) [Group H] [Fintype H] (E : Finset (V × V)) : ℝ :=
  𝔼 f : V → H, if holds ⊥ E f then (1 : ℝ) else 0

lemma density_eq (E : Finset (V × V)) : density H E = mass (⊤ : Subgroup H) ⊥ E ∅ := by
  simp only [mass,density,global_weight]

lemma density_decomp (J N : Subgroup H) (E : Finset (V × V)) :
    density H E - mass J N E ∅ = 𝔼 f, (if holds ⊥ E f ∧ ¬inside J f then (1:ℝ) else 0) := by
  rw [density_eq,mass,mass,←Finset.expect_sub_distrib]
  simp only [loss_eq]

lemma mass_le_density (J N : Subgroup H) (E : Finset (V × V)) : mass J N E ∅ ≤ density H E := by
  rw [←sub_nonneg,density_decomp]
  exact Finset.expect_nonneg fun f _ => by split <;> simp

lemma mass_lt_density (N : Subgroup H) (hj : J ≠ ⊤) (he : E.Nonempty) :
    mass J N E ∅ < density H E := by
  obtain ⟨a,_⟩ := he
  obtain ⟨x,hx⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr hj)
  rw [←sub_pos,density_decomp]
  refine expect_strict (fun _ => by split <;> simp) (i:=fun _ => x) ?_
  simp [holds,inside,hx.2,show Nonempty V from ⟨a.1⟩]

end CommutingGraph
