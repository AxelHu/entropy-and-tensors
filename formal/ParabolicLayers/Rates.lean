import ParabolicLayers.System

/-! Uniform estimates for every product, and every nonzero vector, in Euclidean norm. -/

noncomputable section
namespace ParabolicLayers
open Finset Metric MeasureTheory Filter Topology
open scoped Classical

def length₂ (p : Plane) := Real.sqrt (p.1^2 + p.2^2)

lemma length₂_first (p : Plane) : |p.1| ≤ length₂ p := by
  rw [length₂,←Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

lemma length₂_upper (p : Plane) : length₂ p ≤ |p.1|+|p.2| := by
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  nlinarith [sq_abs p.1,sq_abs p.2,mul_nonneg (abs_nonneg p.1) (abs_nonneg p.2)]

lemma horizontal (l : List Digit) (p : Plane) :
    (l.foldr lin p).1 = p.1/2^l.length := by
  induction l with
  | nil => simp
  | cons d l ih => simp only [List.foldr_cons,lin,ih,List.length_cons,pow_succ]; ring

lemma vertical (l : List Digit) (p : Plane) (hp : p.1 = 0) :
    (l.foldr lin p).2 = p.2/4^l.length := by
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [List.foldr_cons,lin,ih,List.length_cons,pow_succ,horizontal,hp]
    ring

lemma lower_row_bound (l : List Digit) (p : Plane) :
    |(l.foldr lin p).2| ≤ (2*|p.1|+|p.2|)/2^l.length := by
  induction l with
  | nil => simp [abs_nonneg]
  | cons d l ih =>
    rw [List.foldr_cons,List.length_cons,pow_succ]
    change |(l.foldr lin p).2/4 + u d * (l.foldr lin p).1| ≤ _
    refine (abs_add_le _ _).trans ?_
    rw [horizontal,abs_div,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<4),
      abs_of_nonneg (u_bounds d).1,abs_of_pos (by positivity : 0 < (2:ℝ)^l.length)]
    have he := mul_le_mul_of_nonneg_right (u_bounds d).2
      (div_nonneg (abs_nonneg p.1) (by positivity : 0 ≤ (2:ℝ)^l.length))
    have hn := div_nonneg (abs_nonneg p.2) (by positivity : 0 ≤ (2:ℝ)^l.length)
    have hk := div_nonneg (abs_nonneg p.1) (by positivity : 0 ≤ (2:ℝ)^l.length)
    rw [←div_div,add_div]
    rw [add_div] at ih
    rw [mul_div_assoc] at ih ⊢
    linarith

lemma length₂_bounds (l : List Digit) (p : Plane) :
    |p.1| / 2^l.length ≤ length₂ (l.foldr lin p) ∧
    length₂ (l.foldr lin p) ≤ (3*|p.1| + |p.2|)/2^l.length := by
  have he : |(l.foldr lin p).1| = |p.1|/2^l.length := by
    rw [horizontal,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^l.length)]
  constructor
  · exact he.symm.trans_le (length₂_first _)
  · refine (length₂_upper _).trans ?_
    rw [he]
    refine (add_le_add le_rfl (lower_row_bound l p)).trans_eq ?_
    ring

lemma length₂_second (p : Plane) : |p.2| ≤ length₂ p := by
  rw [length₂,←Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))

lemma lower_row_split (l : List Digit) (p : Plane) :
    (l.foldr lin p).2 = (l.foldr lin (p.1,0)).2 + p.2/4^l.length := by
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [List.foldr_cons,lin,ih,List.length_cons,pow_succ,horizontal]
    ring

lemma inverse_bound (l : List Digit) (p : Plane) :
    length₂ p / 4^l.length ≤ 4 * length₂ (l.foldr lin p) := by
  have he := (length₂_bounds l p).1
  have hd := lower_row_bound l (p.1,0)
  simp only [abs_zero,add_zero,mul_div_assoc] at hd
  have hf : |p.2| / 4^l.length ≤ 3 * length₂ (l.foldr lin p) := by
    have hl := abs_sub (l.foldr lin p).2 (l.foldr lin (p.1,0)).2
    rw [show (l.foldr lin p).2-(l.foldr lin (p.1,0)).2 =
        p.2/4^l.length from sub_eq_iff_eq_add'.mpr (lower_row_split l p),
        abs_div,abs_of_pos (by positivity : 0 < (4:ℝ)^l.length)] at hl
    linarith [length₂_second (l.foldr lin p)]
  have hg : |p.1| / 4^l.length ≤ |p.1| / 2^l.length := by
    gcongr
    norm_num
  refine (div_le_div_of_nonneg_right (length₂_upper p) (by positivity : (0:ℝ) ≤ 4^l.length)).trans ?_
  rw [add_div]
  linarith

end ParabolicLayers
