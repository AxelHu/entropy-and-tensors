import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two additive clocks; the mixed clock is the max-plus product of their prefixes. -/
noncomputable section
open Finset
namespace PeakPressure
set_option maxHeartbeats 1200000
variable {ι : Type*}

def dy (x : ℝ) : ℝ := (2 : ℝ) ^ x

@[simp] theorem dy_zero : dy 0 = 1 := by simp [dy]

theorem dy_pos (x : ℝ) : 0 < dy x := Real.rpow_pos_of_pos (by norm_num) _

theorem dy_add (x y : ℝ) : dy (x + y) = dy x * dy y :=
  Real.rpow_add (by norm_num) _ _

theorem dy_scale (x y : ℝ) : dy x * dy y = dy (x + y) := (dy_add x y).symm

theorem dy_mono : Monotone dy := fun _ _ h =>
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

def total (a : ι → ℝ) : List ι → ℝ
| [] => 0
| i :: w => a i + total a w

@[simp] theorem total_app (a : ι → ℝ) (v z : List ι) :
    total a (v ++ z) = total a v + total a z := by
  induction v with
  | nil => simp [total]
  | cons i v ih => simp only [List.cons_append, total, ih, add_assoc]

def peak (a b : ι → ℝ) : List ι → ℝ
| [] => 0
| i :: w => max (b i + total b w) (a i + peak a b w)

variable (a b : ι → ℝ)

theorem mixed_le (v z : List ι) :
    total a v + total b z ≤ peak a b (v ++ z) := by
  induction v with
  | nil =>
    cases z with
    | nil => simp [peak, total]
    | cons i z => simp [peak, total]
  | cons i v ih =>
    rw [List.cons_append, total, peak, add_assoc]
    exact le_max_of_le_right (add_le_add_right ih _)

theorem left_le (w : List ι) : total a w ≤ peak a b w := by
  simpa [total] using mixed_le a b w []

theorem right_le (w : List ι) : total b w ≤ peak a b w := by
  simpa [total] using mixed_le a b [] w

theorem attain (w : List ι) : ∃ v z : List ι, w = v ++ z ∧
    peak a b w = total a v + total b z := by
  induction w with
  | nil => exact ⟨[], [], rfl, by simp [total, peak]⟩
  | cons i w ih =>
    rcases le_total (a i + peak a b w) (b i + total b w) with h | h
    · exact ⟨[], i :: w, rfl, by simp only [peak, max_eq_left h, total, zero_add]⟩
    obtain ⟨v,z,hw,e⟩ := ih
    refine ⟨i :: v,z,by simp [hw],?_⟩
    rw [peak, max_eq_right h, e, total, add_assoc]

theorem split_clock {v z : List ι} (h : peak a b (v ++ z) = total a v + total b z) :
    total b v ≤ total a v ∧ total a z ≤ total b z := by
  have x := left_le a b (v ++ z)
  have y := right_le a b (v ++ z)
  rw [total_app, h] at x y
  constructor <;> linarith

theorem last_step (w : List ι) (i : ι) :
    peak a b (w ++ [i]) = max (peak a b w + b i) (total a w + a i) := by
  induction w with
  | nil => simp [total, peak]
  | cons j w ih =>
    rw [List.cons_append, peak, total_app, ih, peak, total, total, total, add_zero,
      add_max, max_add, ← max_assoc, ← add_assoc, ← add_assoc, ← add_assoc]

theorem step_bounds {l u : ℝ} (hl : ∀ i, l ≤ b i)
    (ha : ∀ i, a i ≤ u) (hb : ∀ i, b i ≤ u) (w : List ι) (i : ι) :
    peak a b w + l ≤ peak a b (w ++ [i]) ∧
    peak a b (w ++ [i]) ≤ peak a b w + u := by
  rw [last_step]
  exact ⟨le_max_of_le_left (add_le_add_right (hl i) _),
    max_le (add_le_add_right (hb i) _) (add_le_add (left_le a b _) (ha i))⟩

end PeakPressure
