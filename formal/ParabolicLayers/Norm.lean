import ParabolicLayers.Numerals

/-! The quadratic norm estimate for the two superposed binary labels. -/

noncomputable section
namespace ParabolicLayers
open Finset Metric MeasureTheory Filter Topology
open scoped Classical

lemma no_root {a b : ℤ} (hne : a ≠ 0 ∨ b ≠ 0) : a^2-2*b^2 ≠ 0 := by
  intro h
  by_cases hb : b = 0
  · subst b
    simp at h
    exact hne.elim (fun x => x h) (fun x => x rfl)
  have he : (a:ℝ)^2 - 2*(b:ℝ)^2 = 0 := by exact_mod_cast h
  have hf : ((a:ℝ)-Real.sqrt 2*b)*((a:ℝ)+Real.sqrt 2*b) = 0 := by
    linear_combination he - (b:ℝ)^2 * (Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ)))
  have hi := irrational_sqrt_two.mul_intCast hb
  rcases mul_eq_zero.mp hf with hh|hh
  · exact hi.ne_int a (by linarith)
  · apply hi.ne_int (-a)
    push_cast
    linarith

lemma norm_gap {a b : ℤ} {M : ℝ} (hne : a ≠ 0 ∨ b ≠ 0)
    (ha : |(a:ℝ)| ≤ M) (hb : |(b:ℝ)| ≤ M) :
    1 ≤ |(a:ℝ)+Real.sqrt 2*b| * (3*M) := by
  have he : 1 ≤ |(a:ℝ)^2-2*(b:ℝ)^2| := by exact_mod_cast Int.one_le_abs (no_root hne)
  have hf : (a:ℝ)^2-2*(b:ℝ)^2 =
      ((a:ℝ)+Real.sqrt 2*b)*((a:ℝ)-Real.sqrt 2*b) := by
    linear_combination (b:ℝ)^2 * (Real.sq_sqrt (by norm_num : 0 ≤ (2:ℝ)))
  rw [hf,abs_mul] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith [root_bounds.2,abs_nonneg (b:ℝ)]

lemma label_abs {n : ℕ} (x y : Bits n) :
    |((label 2 x - label 2 y : ℤ):ℝ)| ≤ (2:ℝ)^n := by
  push_cast
  rw [abs_sub_le_iff]
  have hx := label_lt (by norm_num : (2:ℤ) ≤ 2) x
  have hy := label_lt (by norm_num : (2:ℤ) ≤ 2) y
  constructor
  · exact_mod_cast (by omega : label 2 x - label 2 y ≤ (2:ℤ)^n)
  · exact_mod_cast (by omega : label 2 y - label 2 x ≤ (2:ℤ)^n)

end ParabolicLayers
