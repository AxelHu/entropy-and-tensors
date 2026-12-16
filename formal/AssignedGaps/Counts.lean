import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.Interval
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-! Counting and spacing on a two-sided clock. -/
open Finset
namespace AssignedGaps
set_option maxHeartbeats 1200000

noncomputable section
open scoped Classical

abbrev Times := Set ℤ
def hit (E : Times) (x : ℤ) : ℝ := if x ∈ E then 1 else 0
def count (E : Times) (a b : ℤ) : ℝ := ∑ x ∈ Ico a b, hit E x
def Fits (E : Times) (r C : ℝ) : Prop :=
  ∀ a b : ℤ, a ≤ b → |count E a b - r * (b - (a:ℝ))| ≤ C
def Spaced (E : Times) (R : ℤ) : Prop :=
  ∀ x ∈ E, ∀ y ∈ E, x ≠ y → R ≤ |x-y|
def move (E : Times) (q : ℤ) : Times := {x | x + q ∈ E}

theorem shift_mem {E : Times} {q x : ℤ} : x ∈ move E q ↔ x + q ∈ E := Iff.rfl

theorem slide {E : Times} (q : ℤ) {x : ℤ} (hx : x ∈ E) : x - q ∈ move E q := by
  simpa only [shift_mem,sub_add_cancel] using hx

@[simp] theorem hit_yes {E : Times} {x : ℤ} (h : x ∈ E) : hit E x = 1 := if_pos h
@[simp] theorem hit_no {E : Times} {x : ℤ} (h : x ∉ E) : hit E x = 0 := if_neg h

theorem hit_nn (E : Times) (x : ℤ) : 0 ≤ hit E x := by unfold hit;split <;> simp
theorem hit_le (E : Times) (x : ℤ) : hit E x ≤ 1 := by unfold hit;split <;> simp

theorem cnt_nn (E : Times) (a b : ℤ) : 0 ≤ count E a b :=
   sum_nonneg (fun i _ => hit_nn E i)

theorem card_len {a b : ℤ} (h : a ≤ b) : (#(Ico a b) : ℝ) = b - (a:ℝ) := by
  rw [Int.card_Ico,← Int.cast_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr h),Int.cast_sub]

theorem cnt_le (E : Times) {a b : ℤ} (h : a ≤ b) : count E a b ≤ b - (a:ℝ) :=
  calc count E a b
       _ ≤ ∑ _x ∈ Ico a b, (1:ℝ) := sum_le_sum fun i _ => hit_le E i
       _ = _ := by rw [sum_const,nsmul_eq_mul,mul_one,card_len h]

theorem cnt_mono {E F : Times} (h : E ⊆ F) (a b : ℤ) :
    count E a b ≤ count F a b := by
  apply sum_le_sum;intro i _
  by_cases hi : i ∈ E
  · rw [hit_yes hi,hit_yes (h hi)]
  · rw [hit_no hi];apply hit_nn

theorem cnt_move (E : Times) (q a b : ℤ) :
    count (move E q) a b = count E (a+q) (b+q) := by
  exact sum_Ico_add' (hit E) a b q

theorem cnt_add (E : Times) {a b c : ℤ} (ha : a ≤ b) (hb : b ≤ c) :
    count E a b + count E b c = count E a c := by
  have hD : Disjoint (Ico a b) (Ico b c) := by
    simp only [disjoint_left,mem_Ico];omega
  have hh : Ico a b ∪ Ico b c = Ico a c := by
    ext x;simp only [mem_union,mem_Ico];omega
  unfold count;rw [← sum_union hD,hh]

@[simp] theorem cnt_refl (E : Times) (x : ℤ) : count E x x = 0 := by simp [count]
@[simp] theorem cnt_one (E : Times) (x : ℤ) : count E x (x+1) = hit E x := by
  have h : Ico x (x+1) = {x} := by ext i;simp only [mem_singleton,mem_Ico];omega
  simp [count,h]

theorem telescope (f : ℤ → ℝ) {a b : ℤ} (h : a ≤ b) :
    ∑ x ∈ Ico a b, (f (x+1) - f x) = f b - f a := by
  induction b, h using Int.le_induction with
  | base => simp
  | succ b hab ih =>
    have hi : Ico a (b+1) = insert b (Ico a b) := by ext i;simp only [mem_insert,mem_Ico];omega
    rw [hi,sum_insert (by simp),ih];ring

theorem Fits.upper {E : Times} {r C : ℝ} (hf : Fits E r C) {a b : ℤ}
    (h : a ≤ b) : count E a b ≤ r * (b - (a:ℝ)) + C :=
   by linarith [(abs_le.mp (hf a b h)).2]

theorem Fits.lower {E : Times} {r C : ℝ} (hf : Fits E r C) {a b : ℤ}
    (h : a ≤ b) : r * (b - (a:ℝ)) - C ≤ count E a b :=
   by linarith [(abs_le.mp (hf a b h)).1]

theorem cnt_eq_card (E : Times) (a b : ℤ) :
    count E a b = (#((Ico a b).filter (· ∈ E)) : ℝ) := by
  unfold count hit;rw [← sum_filter];simp
end

end AssignedGaps
