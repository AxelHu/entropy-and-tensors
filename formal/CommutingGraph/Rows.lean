import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.BigOperators

/-! A looped symmetric relation with subgroup rows, with no universal vertex
except the identity. Commuting lifts on the central quotient are the main example. -/
noncomputable section
namespace CommutingGraph
open Set Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

structure Rows (H : Type*) [Group H] where
  C : H → Subgroup H
  loop : ∀ x, x ∈ C x
  symm : ∀ {x y}, x ∈ C y → y ∈ C x
  unique : ∀ {x}, C x = ⊤ → x = 1

namespace Rows

variable (R : Rows H)

lemma at_one : R.C 1 = ⊤ := by
  exact top_unique (fun x _ => R.symm (one_mem _))

lemma symm_iff (x y : H) : x ∈ R.C y ↔ y ∈ R.C x := ⟨R.symm,R.symm⟩

lemma mul_le (x y : H) : R.C x ⊓ R.C y ≤ R.C (x*y) := by
  exact fun z hz => R.symm (mul_mem (R.symm hz.1) (R.symm hz.2))

def deg (x : H) : ℕ := Nat.card (R.C x)

def rank (x : H) : ℕ := (R.C x).index

variable [Fintype H]

def neighbors (x : H) := Finset.univ.filter fun y => y ∈ R.C x

def high := Finset.univ.filter fun x => 2 < R.rank x

def bulk := (Finset.univ : Finset H).erase 1

@[simp] lemma mem_high {x : H} : x ∈ R.high ↔ 2 < R.rank x := by simp [high]

@[simp] lemma mem_bulk {x : H} : x ∈ bulk ↔ x ≠ 1 := by simp [bulk]

@[simp] lemma mem_neighbors {x y : H} : y ∈ R.neighbors x ↔ y ∈ R.C x :=
  by simp [neighbors]

lemma count_neighbors (x : H) : (R.neighbors x).card = R.deg x := by
  rw [deg,Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype _).symm

lemma deg_one : R.deg 1 = Fintype.card H := by
  rw [deg,at_one]
  simpa only [index_top,one_mul,Nat.card_eq_fintype_card] using
    (⊤ : Subgroup H).index_mul_card

omit [Fintype H] in
lemma rank_one : R.rank 1 = 1 := by rw [rank,at_one,index_top]

lemma high_sub : R.high ⊆ bulk := by
  intro x hx;rw [mem_bulk]
  rintro rfl
  simp [rank_one] at hx

lemma rank_deg (x : H) : R.rank x * R.deg x = Fintype.card H := by
  rw [rank,deg,index_mul_card,Nat.card_eq_fintype_card]

lemma deg_lb {x : H} (hx : x ≠ 1) : 2 ≤ R.deg x := by
  rw [←count_neighbors]
  exact Finset.one_lt_card.mpr ⟨x, R.mem_neighbors.mpr (R.loop _),
    1,R.mem_neighbors.mpr (one_mem _),hx⟩

lemma rank_lb {x : H} (hx : x ≠ 1) : 2 ≤ R.rank x :=
  (R.C x).one_lt_index_of_ne_top (hx ∘ R.unique)

lemma low {x : H} (hx : x ≠ 1) (ht : x ∉ R.high) :
    R.rank x = 2 ∧ 2*R.deg x = Fintype.card H := by
  rw [mem_high] at ht
  have he : R.rank x = 2 := le_antisymm (le_of_not_gt ht) (R.rank_lb hx)
  exact ⟨he,he ▸ R.rank_deg x⟩

end Rows

end CommutingGraph
