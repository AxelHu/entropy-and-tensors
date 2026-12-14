import CommutingGraph.Period

/-! Exact rational grid of the retained, relaxed model. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

variable {V : Type*} [DecidableEq V]

variable [Fintype V] {U J N : Subgroup H}

def base (U N : Subgroup H) (E : Finset (V × V)) :=
  U.index ^ Fintype.card V * Nat.card N ^ E.card

lemma idx_pos (U : Subgroup H) : 0 < U.index := by
  rw [Subgroup.index_eq_card];exact Nat.card_pos

omit [DecidableEq V] in
lemma base_pos (U N : Subgroup H) (E : Finset (V × V)) : 0 < base U N E := by
  unfold base
  have : 0 < U.index := (idx_pos U)
  have : 0 < Nat.card N := Nat.card_pos
  positivity

lemma grid (h : stable J N) (hp : period U J N) (E : Finset (V × V)) :
    ∃ a : ℕ, mass J N ∅ E * base U N E = a := by
  let good (g : V → H ⧸ U) := valid J N ∅ E (fun i => (g i).out)
  let val (g : V → H ⧸ U) := if good g then (size N)⁻¹ ^ E.card else (0 : ℝ)
  have hm : mass J N ∅ E = 𝔼 g, val g := by
    rw [mass,←coset_mean U val]
    refine Finset.expect_congr rfl fun f _ => ?_
    unfold weight val good
    rw [period_iff h hp E f]
  let r := (Finset.univ.filter good).card
  refine ⟨r,?_⟩
  rw [hm,Fintype.expect_eq_sum_div_card]
  have hs : ∑ g, val g = (r:ℝ) * (size N)⁻¹ ^ E.card := by
    unfold val r
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  have he : Fintype.card (V → H ⧸ U) = U.index ^ Fintype.card V := by
    rw [Fintype.card_fun,Subgroup.index_eq_card,Nat.card_eq_fintype_card]
  rw [hs,he,base,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,←cells_card]
  have hu : 0 < (U.index : ℝ) := Nat.cast_pos.mpr (idx_pos U)
  have hn := size_pos N
  change _ * ((U.index : ℝ)^Fintype.card V * size N ^ E.card) = _
  rw [inv_pow]
  field_simp

end CommutingGraph
