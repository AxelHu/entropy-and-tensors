import TriangleClouds.Attractor

/-! Computing similarities for finite words. -/
noncomputable section
namespace TriangleClouds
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

lemma word_in_ball (h : 0 < t) (h' : t < 2/3) (w : List Letter) :
    dist (word t w 0) 0 ≤ 1 := by
  induction w with
  | nil => simp
  | cons i w ih => exact sim_closed h h' i ih

lemma word_dist (h : 0 < t) (w : List Letter) (x y : Space) :
    dist (word t w x) (word t w y) = t^w.length * dist x y := by
  induction w with
  | nil => simp
  | cons i w ih => rw [word_cons,word_cons,sim h,ih,List.length_cons,pow_succ',mul_assoc]

end TriangleClouds
