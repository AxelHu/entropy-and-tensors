import ParabolicLayers.Words
import ParabolicLayers.Norm

/-! Quantitative arithmetic separation of affine words, already at the origin. -/

noncomputable section
namespace ParabolicLayers
open Finset Metric MeasureTheory Filter Topology
open scoped Classical

variable {n : ℕ}

lemma pow_four (n : ℕ) : (4:ℝ)^n = 2^n * 2^n := by
  rw [←mul_pow]
  norm_num

lemma X_gap {i j i' j' : Bits n} (h : i ≠ i' ∨ j ≠ j') :
    1/(15*4^n) ≤ |X i j - X i' j'| := by
  have ht : label 2 i-label 2 i' ≠ 0 ∨ label 2 j-label 2 j' ≠ 0 := by
    have hi := label_injective (n:=n) (by norm_num : (2:ℤ) ≤ 2)
    exact h.imp (fun e => sub_ne_zero.mpr (hi.ne e)) (fun e => sub_ne_zero.mpr (hi.ne e))
  have he := norm_gap ht (label_abs i i') (label_abs j j')
  push_cast at he
  rw [X,X,←sub_div,abs_div,abs_of_pos (by positivity : 0 < (5:ℝ)*2^n),
    div_le_div_iff₀ (by positivity) (by positivity),pow_four]
  have hq : (label 2 i:ℝ) + Real.sqrt 2 * label 2 j -
      ((label 2 i':ℝ) + Real.sqrt 2 * label 2 j') =
      (label 2 i:ℝ) - label 2 i' + Real.sqrt 2 * ((label 2 j:ℝ) - label 2 j') := by ring
  rw [hq]
  linear_combination 5 * (2:ℝ)^n * he

lemma X_fixed_gap {i i' : Bits n} (h : i ≠ i') (j : Bits n) :
    1/(5*2^n) ≤ |X i j - X i' j| := by
  rw [X,X,←sub_div,add_sub_add_right_eq_sub,abs_div,
    abs_of_pos (by positivity : 0 < (5:ℝ)*2^n)]
  exact div_le_div_of_nonneg_right (label_gap (by norm_num) h) (by positivity)

lemma Z_gap {k k' : Bits n} (h : k ≠ k') :
    4/(10*4^n) ≤ |Z k - Z k'| := by
  rw [Z,Z,←sub_div,←mul_sub,abs_div,abs_mul,
    abs_of_pos (by positivity : 0 < (10:ℝ)*4^n),abs_of_pos (by norm_num : 0 < (4:ℝ))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact le_mul_of_one_le_right (by norm_num) (label_gap (by norm_num) h)

lemma act_gap {x y : Word n} (hne : x ≠ y) (p : Plane) :
    1 / (15 * 4^n) ≤ dist (act x p) (act y p) := by
  let i : Bits n := fun l => (x l).1
  let j : Bits n := fun l => (x l).2.1
  let k : Bits n := fun l => (x l).2.2
  let i' : Bits n := fun l => (y l).1
  let j' : Bits n := fun l => (y l).2.1
  let k' : Bits n := fun l => (y l).2.2
  change _ ≤ dist (act (zip i j k) p) (act (zip i' j' k') p)
  rw [act_zip,act_zip,Prod.dist_eq]
  by_cases h : i ≠ i' ∨ j ≠ j'
  · apply le_max_of_le_left
    rw [Real.dist_eq]
    dsimp [bend]
    rw [add_sub_add_left_eq_sub]
    exact X_gap h
  push Not at h
  have hk : k ≠ k' := by
    intro he
    apply hne
    change zip i j k = zip i' j' k'
    rw [h.1,h.2,he]
  apply le_max_of_le_right
  rw [Real.dist_eq,h.1,h.2]
  dsimp [bend]
  rw [add_sub_add_right_eq_sub,add_sub_add_left_eq_sub]
  refine le_trans ?_ (Z_gap hk)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [show 0 < (4:ℝ)^n by positivity]

theorem exponential_separation {x y : Word n} (hne : x ≠ y) (p : Plane) :
    (1/60:ℝ)^n ≤ dist (act x p) (act y p) := by
  have hn : 1 ≤ n := by
    by_contra! h
    have hh : n = 0 := by omega
    subst n
    exact hne (Subsingleton.elim _ _)
  refine le_trans ?_ (act_gap hne p)
  rw [div_pow,one_pow,show (60:ℝ) = 15*4 by norm_num,mul_pow]
  apply one_div_le_one_div_of_le (by positivity)
  gcongr
  simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 15) hn

end ParabolicLayers
