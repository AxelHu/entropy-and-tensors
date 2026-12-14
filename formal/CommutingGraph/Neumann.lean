import CommutingGraph.Cluster
import Mathlib.GroupTheory.GroupAction.ConjAct

/-! Two budgets: elementary and unconditional, or polynomial from the specified Fitting estimate. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

omit [Fintype H] in
lemma two_nilpotent {A : Subgroup H} (h : Two A) : Group.IsNilpotent A := by
  refine nilpotent_iff_lowerCentralSeries.mpr ⟨2,?_⟩
  apply Subgroup.map_injective A.subtype_injective
  change Subgroup.map A.subtype ⁅_root_.commutator A,⊤⁆ = _
  have he : Subgroup.map A.subtype ⊤ = A := by ext; simp
  rw [map_commutator,map_subtype_commutator,he,Subgroup.map_bot]
  exact h

omit [Fintype H] in
lemma derived_card (U : Subgroup H) : Nat.card ↥⁅U,U⁆ = Nat.card (_root_.commutator U) := by
  rw [←map_subtype_commutator,card_map_of_injective U.subtype_injective]

omit [Fintype H] in
lemma power_price {b n : ℕ} (hb : 0 < b) (hc : (b:ℝ)⁻¹ ≤ commProb H) (U : Subgroup H)
    (hp : (U.index : ℝ) * (Nat.card (_root_.commutator U):ℝ) ≤ ((commProb H:ℝ)⁻¹)^n) :
    budget U ≤ b^n := by
  have he := inv_anti₀ (by positivity) hc
  rw [inv_inv] at he
  have ht := hp.trans (pow_le_pow_left₀ (inv_nonneg.mpr (le_trans (by positivity) hc)) he n)
  rw [budget,derived_card]
  exact_mod_cast ht

omit [Fintype H] in
lemma lift_budget (A : Subgroup H) (U : Subgroup A) :
    budget (U.map A.subtype) = budget U * A.index := by
  rw [budget,budget,index_map_subtype,← map_commutator,card_map_of_injective A.subtype_injective,
    mul_right_comm]

def elementary (b : ℕ) := b^15 * coarse b

theorem elementary_budget {b : ℕ} (hb : 0 < b) (hc : (b:ℝ)⁻¹ ≤ commProb H) :
    ∃ K : Subgroup H, K.Normal ∧ Two K ∧ budget K ≤ elementary b := by
  obtain ⟨A,hA,hi,ht⟩ := elementary_two hb hc
  letI := two_nilpotent ht
  obtain ⟨U,hU,hu,hp⟩ := GroupCompression.characteristic_neumann A
  refine ⟨U.map A.subtype,inferInstance,?_,?_⟩
  · rw [Two,←map_commutator,←map_commutator,hu,Subgroup.map_bot]
  rw [lift_budget]
  exact Nat.mul_le_mul (power_price hb (hc.trans (GroupCompression.cp_mono A)) U hp) hi

def FittingInput (H : Type*) [Group H] :=
  ∃ F : Subgroup H, Group.IsNilpotent F ∧ F.Characteristic ∧
    (F.index:ℝ) ≤ commProb F * ((commProb H:ℝ)⁻¹)^2

theorem polynomial_budget {b : ℕ} (hb : 0 < b) (hc : (b:ℝ)⁻¹ ≤ commProb H)
    (h : FittingInput H) : ∃ K : Subgroup H, K.Normal ∧ Two K ∧ budget K ≤ b^16 := by
  obtain ⟨F,hn,hf,hr⟩ := h
  obtain ⟨U,hU,hu,hp⟩ := (GroupCompression.neumann_reduction F hf hr).2
  exact ⟨U,inferInstance,hu,power_price hb hc U hp⟩

end CommutingGraph
