import SimilarityDimension.BitPrice
import DiagonalOverlap.Uniform

/-! One compatible family of finite shifts for grids at arbitrarily many levels. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real Module
variable {m : ℕ} [NeZero m]

def width (m : ℕ) := log ((m:ℝ)^2+1)

lemma width_pos (m : ℕ) [NeZero m] : 0 < width m := by
  apply log_pos
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  nlinarith

lemma width_exp (m : ℕ) : exp (width m) = (m:ℝ)^2+1 := exp_log (by positivity)

def tick (s : Fin m) (x : ℝ) := ⌊x + s.val/(m:ℝ)⌋

lemma tick_grow {x y : ℝ} (s : Fin m) (h : tick s x < tick s y) :
    tick s (exp (width m)*x) < tick s (exp (width m)*y) := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  let k : ℤ := tick s y
  let r : ℤ := ((m:ℤ)^2+1)*k-m*s.val
  have hx : x+s.val/(m:ℝ) < k := Int.floor_lt.mp h
  have hy : (k:ℝ) ≤ y+s.val/(m:ℝ) := Int.floor_le _
  have he (z : ℝ) : exp (width m)*z+s.val/m =
      ((m:ℝ)^2+1)*(z+s.val/m)-m*s.val := by
    rw [width_exp]
    field_simp
    ring
  unfold tick
  refine lt_of_lt_of_le (b:=r) ?_ ?_
  · rw [Int.floor_lt,he]
    unfold r
    push_cast
    exact sub_lt_sub_right (mul_lt_mul_of_pos_left hx (by positivity)) _
  rw [Int.le_floor,he]
  unfold r
  push_cast
  exact sub_le_sub (mul_le_mul_of_nonneg_left hy (by positivity)) le_rfl

lemma tick_nest {x y : ℝ} (s : Fin m) (h : tick s (exp (width m)*x) =
    tick s (exp (width m)*y)) : tick s x = tick s y := by
  rcases lt_trichotomy (tick s x) (tick s y) with e|e|e
  · exact ((tick_grow s e).ne h).elim
  exacts [e,((tick_grow s e).ne h.symm).elim]

lemma tick_single {x y : ℝ} (h : x ≤ y) (he : (y-x)*m < 1) {s t : Fin m}
    (hs : tick s x ≠ tick s y) (ht : tick t x ≠ tick t y) : ¬s < t := by
  intro e
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have eh (a : Fin m) (ha : tick a x ≠ tick a y) : tick a x < tick a y :=
    lt_of_le_of_ne (Int.floor_mono (add_le_add_left h _)) ha
  have ha := eh s hs
  have hb := eh t ht
  have hc : tick s y ≤ tick t x := by
    apply Int.floor_mono
    have hi : (s.val:ℝ)+1 ≤ t.val := by exact_mod_cast (show s.val+1 ≤ t.val from e)
    field_simp
    linarith
  have hd : tick t y ≤ tick s x + 1 := by
    simpa [tick] using floor_near (x:=y+t.val/(m:ℝ)) (y:=x+s.val/m) (n:=1) (by
      have hi : (t.val:ℝ)+1 ≤ m := by exact_mod_cast t.isLt
      have hj : 0 ≤ (s.val:ℝ) := by positivity
      push_cast
      field_simp
      linarith)
  omega


lemma tick_mismatch {x y : ℝ} (h : |x-y| * m < 1) :
    mean (uniform (Fin m)) (fun s => mark (tick s x ≠ tick s y)) ≤ (m:ℝ)⁻¹ := by
  by_cases hf : ∀ s : Fin m, tick s x = tick s y
  · simp [mark,hf]
  push Not at hf
  obtain ⟨s,hs⟩ := hf
  have he {t : Fin m} (ht : tick t x ≠ tick t y) : s = t := by
    rcases le_total x y with e|e
    · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr e)] at h
      exact le_antisymm (not_lt.mp (tick_single e h ht hs)) (not_lt.mp (tick_single e h hs ht))
    rw [abs_of_nonneg (sub_nonneg.mpr e)] at h
    exact le_antisymm (not_lt.mp (tick_single e h ht.symm hs.symm))
      (not_lt.mp (tick_single e h hs.symm ht.symm))
  refine le_trans (mean_mono _ (g:=hit s) ?_) (by simp [uni_hit])
  intro t
  by_cases ht : tick t x ≠ tick t y
  · rw [←he ht]
    simp [hit,mark,hs]
  simp [hit,mark,ht]
  split <;> norm_num

end SimilarityDimension
