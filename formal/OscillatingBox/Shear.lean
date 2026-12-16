import OscillatingBox.Pattern

/-! An upper triangular-path estimate in the lower triangular coordinates. -/
noncomputable section
namespace OscillatingBox
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

def slope (i : Bool) : ℝ := if i then 1/2 - s 24 else 0

def shear : Pattern → ℝ
  | [] => 0
  | i::w => slope i * s (a w) + s (byv i) * shear w

lemma slope_range (i : Bool) : 0 ≤ slope i ∧ slope i ≤ s (ax i) := by
  cases i <;> norm_num [slope,s,ax]

lemma shear_nonneg (w : Pattern) : 0 ≤ shear w := by
  induction w with
  | nil => exact le_rfl
  | cons i w ih =>
    exact add_nonneg (mul_nonneg (slope_range i).1 (s_nonneg _))
      (mul_nonneg (s_nonneg _) ih)

lemma propagate (i : Bool) (w : Pattern) :
    s (M (i::w)) * s (byv i) ≤ s (ax i) * s (M w) := by
  rw [← s_add,← s_add]
  apply s_anti
  have h := b_plus_M (i::w)
  have h' := b_plus_M w
  rw [b_cons,D] at h
  omega

lemma shear_bound (w : Pattern) :
    s (M w) * shear w ≤ w.length * s (a w) := by
  induction w with
  | nil => simp [shear]
  | cons i w ih =>
    rw [shear,mul_add,←mul_assoc,←mul_assoc, List.length_cons,Nat.cast_add,
      Nat.cast_one,add_mul,one_mul,a_cons,s_add,add_comm (_ * (_*_))]
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_left (slope_range i).1 (s_le_one _)).trans (slope_range i).2)
        (s_nonneg _)
    · calc
        _ ≤ (s (ax i) * s (M w)) * shear w :=
          mul_le_mul_of_nonneg_right (propagate i w) (shear_nonneg _)
        _ = s (ax i) * (s (M w) * shear w) := by ring
        _ ≤ s (ax i) * (w.length * s (a w)) := mul_le_mul_of_nonneg_left ih (s_nonneg _)
        _ = _ := by ring

lemma F_shift (t : ℝ) (d : Letter) (p : Plane) (x y : ℝ) :
    F t d (p.1+x,p.2+y) =
      ((F t d p).1+s (ax (kind d))*x,
       (F t d p).2+slope (kind d)*x+s (byv (kind d))*y) := by
  rcases d with ⟨i,j⟩|u <;> ext <;> norm_num [F,kind,ax,byv,slope,s] <;> ring

lemma word_shift (t : ℝ) (w : List Letter) (p : Plane) (x y : ℝ) :
    w.foldr (F t) (p.1+x,p.2+y) =
      ((w.foldr (F t) p).1+s (a (patt w))*x,
       (w.foldr (F t) p).2+shear (patt w)*x+s (b (patt w))*y) := by
  induction w with
  | nil => simp [patt,shear]
  | cons i w ih =>
    simp only [List.foldr_cons,ih,patt,List.map_cons,a_cons,b_cons,shear,s_add]
    rw [add_assoc,F_shift]
    ext <;> simp <;> ring

lemma word_eval (t : ℝ) (w : List Letter) (p : Plane) :
    w.foldr (F t) p =
      ((w.foldr (F t) (0,0)).1+s (a (patt w))*p.1,
       (w.foldr (F t) (0,0)).2+shear (patt w)*p.1+s (b (patt w))*p.2) := by
  simpa using word_shift t w (0,0) p.1 p.2

end OscillatingBox
