import ClassThree.Count
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! # Ingleton score and restriction losses -/
namespace ClassThree
open Subgroup
noncomputable section
variable {G : Type*} [Group G] [Finite G] (A B C D : Subgroup G)

def Ing : Prop :=
  Nat.card (A ⊓ B : Subgroup G) * Nat.card (A ⊓ C : Subgroup G) *
    Nat.card (A ⊓ D : Subgroup G) * Nat.card (B ⊓ C : Subgroup G) *
    Nat.card (B ⊓ D : Subgroup G) ≤
  Nat.card A * Nat.card B * Nat.card (C ⊓ D : Subgroup G) *
    Nat.card (A ⊓ B ⊓ C : Subgroup G) * Nat.card (A ⊓ B ⊓ D : Subgroup G)

def wt (A : Subgroup G) := Real.log (Nat.card A)

def score := wt (A ⊓ B) + wt (A ⊓ C) + wt (A ⊓ D) + wt (B ⊓ C) + wt (B ⊓ D)
    - wt A - wt B - wt (C ⊓ D) - wt (A ⊓ B ⊓ C) - wt (A ⊓ B ⊓ D)

theorem pos (A : Subgroup G) : 0 < (Nat.card A : ℝ) := by exact_mod_cast Nat.card_pos

theorem ing_iff : Ing A B C D ↔ score A B C D ≤ 0 := by
  unfold Ing
  have h (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
      x ≤ y ↔ Real.log x ≤ Real.log y := by
    rw [Real.log_le_log_iff (by exact_mod_cast hx) (by exact_mod_cast hy)]
    norm_cast
  rw [h _ _ (by repeat' first | apply Nat.mul_pos | exact Nat.card_pos)
    (by repeat' first | apply Nat.mul_pos | exact Nat.card_pos)]
  have sum5 (v w x y z : Subgroup G) :
      Real.log ((Nat.card v : ℝ) * Nat.card w * Nat.card x * Nat.card y * Nat.card z) =
        wt v + wt w + wt x + wt y + wt z := by
    unfold wt
    have p := (pos v).ne'
    have q := mul_ne_zero p (pos w).ne'
    have r := mul_ne_zero q (pos x).ne'
    rw [Real.log_mul (mul_ne_zero r (pos y).ne') (pos z).ne',
      Real.log_mul r (pos y).ne',Real.log_mul q (pos x).ne',Real.log_mul p (pos w).ne']
  simp only [Nat.cast_mul,sum5,score]
  constructor <;> intro h' <;> linarith only [h']

omit [Finite G] in
theorem swap₁ : score B A C D = score A B C D := by
  unfold score; rw [inf_comm B A]; ring

omit [Finite G] in
theorem swap₂ : score A B D C = score A B C D := by
  unfold score; rw [inf_comm D C]; ring

theorem wt_le {A B : Subgroup G} (h : A ≤ B) : wt A ≤ wt B :=
  Real.log_le_log (pos A) (by exact_mod_cast mono h)

theorem loss (M : Subgroup G) {A B : Subgroup G} (h : A ≤ B) :
    wt A - wt (A ⊓ M) ≤ wt B - wt (B ⊓ M) := by
  have ne (X : Subgroup G) : M.relIndex X ≠ 0 :=
    (Nat.pos_of_dvd_of_pos (M.relIndex_dvd_card X) Nat.card_pos).ne'
  have hs (X : Subgroup G) : wt X - wt (X ⊓ M) = Real.log (M.relIndex X) := by
    have he := (M.subgroupOf X).card_mul_index
    rw [within,inf_comm M] at he
    change Nat.card (X ⊓ M : Subgroup G) * M.relIndex X = Nat.card X at he
    have hn : (M.relIndex X : ℝ) ≠ 0 := by exact_mod_cast (ne X)
    unfold wt
    rw [← he, Nat.cast_mul, Real.log_mul (pos _).ne' hn]
    ring
  rw [hs,hs]
  apply Real.log_le_log
  · exact_mod_cast Nat.pos_of_ne_zero (ne A)
  · exact_mod_cast relIndex_le_of_le_right h (ne B)

theorem gain (M : Subgroup G) {A B : Subgroup G} (h : A ≤ B) :
    wt (B ⊓ M) - wt (A ⊓ M) ≤ wt B - wt A := by
  linarith only [loss M h]

theorem fullGain {N M : Subgroup G} [N.Normal] (h : N ≤ M) :
    wt (A ⊔ N) - wt A ≤ wt ((A ⊔ N) ⊓ M) - wt (A ⊓ M) := by
  have eq (X : Subgroup G) : wt (X ⊔ N) + wt (X ⊓ N) = wt X + wt N := by
    unfold wt
    rw [← Real.log_mul (pos _).ne' (pos _).ne',
       ← Real.log_mul (pos _).ne' (pos _).ne',
       ← Nat.cast_mul, ← Nat.cast_mul, inter_card]
  have e := eq (A ⊓ M)
  rw [inf_assoc,inf_eq_right.mpr h] at e
  have le : (A ⊓ M) ⊔ N ≤ (A ⊔ N) ⊓ M :=
    le_inf (sup_le_sup_right inf_le_left _) (sup_le inf_le_right h)
  linarith only [e,eq A,wt_le le]

end
end ClassThree
