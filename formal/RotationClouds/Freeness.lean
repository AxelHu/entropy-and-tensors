import RotationClouds.Attractor
import RotationClouds.Cloud

/-! Freeness for the entire alphabet, including arbitrary insertions of translations. -/
noncomputable section
namespace RotationClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

def word (t : ℝ) (w : List Letter) (x : Space) := w.foldr (F t) x

@[simp] lemma word_nil (t : ℝ) (x : Space) : word t [] x = x := rfl

@[simp] lemma word_cons (t : ℝ) (i : Letter) (w : List Letter) (x : Space) :
    word t (i::w) x = F t i (word t w x) := rfl

variable {t : ℝ} {K : Set Space}

lemma Fixed.word_in (h : Fixed (F t) K) (w : List Letter) {x : Space} (hx : x ∈ K) :
    word t w x ∈ K := by
  induction w with
  | nil => exact hx
  | cons i w ih => exact h.step i ih

lemma word_in_ball (h : 0 < t) (h' : t < 1/2) (w : List Letter) :
    dist (word t w 0) 0 ≤ 1 := by
  induction w with
  | nil => simp
  | cons i w ih => exact sim_closed h h' i ih

lemma word_dist (h : 0 < t) (w : List Letter) (x y : Space) :
    dist (word t w x) (word t w y) = t^w.length * dist x y := by
  induction w with
  | nil => simp
  | cons i w ih => rw [word_cons,word_cons,sim h,ih,List.length_cons,pow_succ',mul_assoc]

lemma subtract_rot (i : Bool) (x y : Space) :
    rot i x - rot i y = rot i (x-y) := by
  ext j
  cases i <;> fin_cases j <;> simp [rot] <;> ring

def skeleton (w : List Letter) := w.filterMap id

lemma word_difference (t : ℝ) (w : List Letter) :
    word t w north - word t w 0 = t^w.length • orbit (skeleton w) := by
  induction w with
  | nil => simp [orbit,skeleton]
  | cons i w ih =>
    cases i with
    | none =>
      rw [word_cons,word_cons,F,F,add_sub_add_right_eq_sub,← smul_sub,ih,smul_smul,
        List.length_cons,pow_succ']
      rfl
    | some j =>
      rw [word_cons,word_cons,F,F,← smul_sub,subtract_rot,ih,scale_rot,smul_smul,
        List.length_cons,pow_succ']
      rfl

lemma word_len (h : 0 < t) (h' : t < 1/2) {u v : List Letter} (he : word t u = word t v) :
    u.length = v.length := by
  have hh := word_dist h u north 0
  rw [he,word_dist h,north_dist,mul_one,mul_one] at hh
  exact (pow_right_strictAnti₀ h (by linarith)).injective hh.symm

lemma word_skeleton (h : 0 < t) (h' : t < 1/2) {u v : List Letter}
    (he : word t u = word t v) : skeleton u = skeleton v := by
  have hh := word_difference t u
  rw [he,word_difference,word_len h h' he] at hh
  have hy := congrArg (fun x => (t^v.length)⁻¹ • x) hh.symm
  simp only [inv_smul_smul₀ (pow_ne_zero v.length h.ne')] at hy
  exact orbit_inj hy

lemma different_parts (h : 0 < t) (h' : t < 1/3) (u v : List Letter) (j : Bool) :
    word t (none::u) ≠ word t (some j::v) := by
  intro he
  have a : dist (word t (some j::v) 0) 0 ≤ t := by
    have a := sim h (some j) (word t v 0) 0
    rw [zero_fixed] at a
    exact a.trans_le (mul_le_of_le_one_right h.le (word_in_ball h (by linarith) v))
  have b : dist (word t (none::u) 0) (F t none 0) ≤ t := by
    exact (sim h none (word t u 0) 0).trans_le
      (mul_le_of_le_one_right h.le (word_in_ball h (by linarith) u))
  rw [he] at b
  have c : dist (F t none 0) 0 = 1-t := by
    rw [F,smul_zero,zero_add,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by linarith : 0 ≤ 1-t),← dist_zero_right,north_dist,mul_one]
  linarith [dist_triangle_left (F t none 0) 0 (word t (some j::v) 0)]

lemma word_inj (h : 0 < t) (h' : t < 1/3) : Function.Injective (word t) := by
  have ht : t < 1/2 := by linarith
  intro u
  induction u with
  | nil =>
    intro v he
    simpa using (word_len h ht he).symm
  | cons i u ih =>
    intro v he
    cases v with
    | nil => have := word_len h ht he; simp at this
    | cons j v =>
      have hij : i = j := by
        cases i <;> cases j
        · rfl
        · exact (different_parts h h' u v _ he).elim
        · exact (different_parts h h' v u _ he.symm).elim
        · have hs := word_skeleton h ht he
          simp [skeleton] at hs
          exact congrArg some hs.1
      obtain rfl := hij
      refine congrArg (List.cons i) (ih ?_)
      funext x
      exact (sim_bijective h i).1 (congrFun he x)

end RotationClouds
