import ExactTuza.Trim

/-! Choose a smaller auxiliary size cap for signed prices. After removing oversized rows the effective price stays exactly the same. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

variable {a b u : ℕ} {v M : ℝ}

structure Effective (a b : ℕ) (v : ℝ) (u : ℕ) : Prop where
  hb : 2 ≤ b
  ha : threshold b ≤ u
  lo : u ≤ a
  lower : 3*(u:ℝ) ≤ 4*(a+v)
  higher : u=a ∨ 4*((a:ℝ)+v) < 3*(u+1)

lemma effective (hb : 2 ≤ b) (ha : threshold b ≤ a)
    (hv : 3*(threshold b:ℝ) ≤ 4*(a+v)) : ∃ u, Effective a b v u := by
  let A := 4*((a:ℝ)+v)/3
  have hh : (threshold b:ℝ) ≤ A := by unfold A; linarith
  have hp : 0 ≤ A := (Nat.cast_nonneg _).trans hh
  have ht : threshold b ≤ ⌊A⌋₊ := Nat.le_floor hh
  refine ⟨min a ⌊A⌋₊,hb,le_min ha ht,min_le_left _ _,?_,?_⟩
  · have hl : (↑(min a ⌊A⌋₊):ℝ) ≤ A := le_trans (by exact_mod_cast min_le_right a ⌊A⌋₊)
      (Nat.floor_le hp)
    unfold A at hl
    linarith
  rcases le_total a ⌊A⌋₊ with h|h
  · exact .inl (min_eq_left h)
  right
  rw [min_eq_right h]
  have hx := Nat.lt_floor_add_one A
  unfold A at hx
  linarith

lemma Effective.rdy (h : Effective a b v u) : Ready u b (u/(256*b)) (1024*b) :=
  ready h.hb h.ha

lemma Effective.shift (h : Effective a b v u) : -(u:ℝ) ≤ 4*((a:ℝ)+v-u) :=
  by linarith [h.lower]

lemma Effective.at_cap (h : Effective a b v u) (hc : Ceiling a b v M) :
    Ceiling u b (a+v-u) M := by
  intro n hn hs
  refine le_trans (le_of_eq ?_) (hc n hn (hs.trans h.lo))
  unfold price; ring

lemma Effective.fee (h : Effective a b v u) : (u:ℝ) ≤ 512*b*↑(u/(256*b)) := by
  let m := u/(256*b)
  have hb := h.hb
  have ht : u < (m+1)*(256*b) :=
    (Nat.div_lt_iff_lt_mul (by omega)).mp (Nat.lt_succ_self m)
  have hp : 0 < m := h.rdy.mp
  exact_mod_cast (by nlinarith : u ≤ 512*b*m)

end ExactTuza
