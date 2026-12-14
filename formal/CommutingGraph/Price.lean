import CommutingGraph.Core

/-! The integer potential halves whenever either coordinate improves. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset
open scoped Classical BigOperators

variable {H : Type*} [Group H]

open scoped commutatorElement
variable [Fintype H]

variable {A B K U W : Subgroup H}

lemma idx_mono (h : A ≤ B) : B.index ≤ A.index :=
  Nat.le_of_dvd (idx_pos _) (index_dvd_of_le h)

omit [Fintype H] in
lemma rel_card (h : A ≤ B) : Nat.card A * A.relIndex B = Nat.card B := by
  simpa only [relIndex_bot_left] using
    Subgroup.relIndex_mul_relIndex ⊥ A B bot_le h

lemma rel_two (h : A < B) : 2 ≤ A.relIndex B := by
  have h₁ : A.relIndex B ≠ 1 := mt relIndex_eq_one.mp h.not_ge
  have h₀ : A.relIndex B ≠ 0 := by
    intro hz
    have he := rel_card h.le
    rw [hz,mul_zero] at he
    exact Nat.card_pos.ne' he.symm
  omega

lemma idx_drop (h : A < B) : 2 * B.index ≤ A.index :=
  (Nat.mul_le_mul_right _ (rel_two h)).trans_eq (relIndex_mul_index h.le)

lemma size_drop (h : A < B) : 2 * Nat.card A ≤ Nat.card B := by
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (rel_two h)).trans_eq (rel_card h.le)

def price (K U : Subgroup H) := (core K U).index * Nat.card ↥⁅U,K⁆

lemma price_pos (K U : Subgroup H) : 0 < price K U :=
  Nat.mul_pos (idx_pos _) Nat.card_pos

lemma price_init (K : Subgroup H) : price K K ≤ K.index * Nat.card ↥⁅K,K⁆ :=
  Nat.mul_le_mul_right _ (idx_mono le_core)

lemma price_outer (h : W ≤ U) (hc : core K U < core K W) : 2 * price K W ≤ price K U := by
  rw [price,price,←mul_assoc]
  exact Nat.mul_le_mul (idx_drop hc) (card_le_of_le (commutator_mono h le_rfl))

lemma price_inner (h : W ≤ U) (hc : ⁅W,K⁆ < ⁅U,K⁆) : 2 * price K W ≤ price K U := by
  rw [price,price,mul_left_comm]
  exact Nat.mul_le_mul (idx_mono (core_le h)) (size_drop hc)

lemma rel_bound {M : ℕ} (hm : 0 < M) (h : A ≤ B) (hs : (M:ℝ)⁻¹ * size B < size A) :
    A.relIndex B ≤ M := by
  have hn : 0 < (M:ℝ) := by positivity
  rw [inv_mul_lt_iff₀ hn,size,size,cells_card,cells_card] at hs
  have he : Nat.card B < M * Nat.card A := by exact_mod_cast hs
  rw [←rel_card h,mul_comm M] at he
  exact (Nat.lt_of_mul_lt_mul_left he).le

omit [Fintype H] in
lemma idx_inter {M : ℕ} (hu : U ≤ K) (ha : A.relIndex K ≤ M) :
    (U ⊓ A).index ≤ U.index * M := by
  have he : (U ⊓ A).relIndex K ≤ U.relIndex K * M :=
    relIndex_inf_le.trans (Nat.mul_le_mul_left _ ha)
  rw [←relIndex_mul_index (inf_le_left.trans hu),←relIndex_mul_index hu,mul_right_comm]
  exact Nat.mul_le_mul_right _ he

end CommutingGraph
