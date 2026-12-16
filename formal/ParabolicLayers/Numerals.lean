import ParabolicLayers.System

/-! Integer labels of binary words in bases two and four. -/

noncomputable section
namespace ParabolicLayers
open Finset Metric MeasureTheory Filter Topology
open scoped Classical

abbrev Bits (n : ℕ) := Fin n → Bool

def label (a : ℤ) : ∀ {n}, Bits n → ℤ
  | 0,_ => 0
  | n+1,w => (if w 0 then a^n else 0) + label a (fun j : Fin n => w j.succ)

variable {n : ℕ} {a : ℤ}

lemma label_lt (ha : 2 ≤ a) (w : Bits n) :
    0 ≤ label a w ∧ label a w < a^n := by
  induction n with
  | zero => simp [label]
  | succ n ih =>
    have h := ih (fun j => w j.succ)
    have hs := mul_le_mul_of_nonneg_left ha (pow_nonneg (by omega : 0 ≤ a) n)
    rw [label,pow_succ]
    split <;> constructor <;> omega

lemma label_injective (ha : 2 ≤ a) : Function.Injective (label a (n:=n)) := by
  induction n with
  | zero => exact fun _ _ _ => Subsingleton.elim _ _
  | succ n ih =>
    intro x y h
    rw [label,label] at h
    have hx := label_lt ha (fun j : Fin n => x j.succ)
    have hy := label_lt ha (fun j : Fin n => y j.succ)
    have he : x 0 = y 0 := by
      cases ex : x 0 <;> cases ey : y 0 <;> simp [ex,ey] at h ⊢ <;> omega
    rw [he] at h
    have ht := ih (add_left_cancel h)
    funext i
    refine Fin.cases he (fun j => ?_) i
    exact congrFun ht j

lemma label_gap (ha : 2 ≤ a) {x y : Bits n} (h : x ≠ y) :
    1 ≤ |(label a x : ℝ) - (label a y : ℝ)| := by
  have ht := Int.one_le_abs (sub_ne_zero.mpr ((label_injective ha).ne h))
  exact_mod_cast ht

end ParabolicLayers
