import SimilarityOverlap.Moment

/-! Conditional deviations on runs, including an unbounded choice of run length up to the finite horizon. -/
noncomputable section
namespace SimilarityOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
namespace Tree
variable {Ω K Z : Type*} [Fintype Ω] (T : Tree Ω K)

def badRun (A t : ℝ) (i m : ℕ) (x : Ω) : Prop :=
  2 * (m : ℝ) * t < ∑ r ∈ Ico i (i+m), T.score A r x

def lateRun (A t : ℝ) (i a n : ℕ) (x : Ω) : Prop :=
  ∃ m ∈ Ico a n, T.badRun A t i m x

lemma badRun_prob {A t : ℝ} (ha : 1 ≤ A) (ht : T.b * Real.exp (-A/2) ≤ t)
    (i m : ℕ) (x : Ω) :
    T.chance i x (T.badRun A t i m) ≤ Real.exp (-m * t) := by
  let b := Real.exp (2 * m * t)
  have h : T.chance i x (T.badRun A t i m) * b ≤ Real.exp (m * t) := by
    unfold chance avg
    rw [←mean_right]
    refine le_trans (mean_mono _ fun y => ?_) (T.mgf_sum ha ht i m x)
    by_cases h : T.badRun A t i m y
    · rw [bit_yes h,one_mul]
      exact (Real.exp_lt_exp.mpr h).le
    rw [bit_no h, zero_mul]
    exact (Real.exp_pos _).le
  refine le_of_mul_le_mul_right (h.trans_eq ?_) (show 0 < b from Real.exp_pos _)
  unfold b
  rw [←Real.exp_add]
  congr 1
  ring

lemma goodRun_bound {A t : ℝ} {i m : ℕ} {x : Ω}
    (h : ¬T.badRun A t i m x) :
    (∑ r ∈ Ico i (i+m), T.J r x) ≤
      4 * m * t + 2 * A * ∑ r ∈ Ico i (i+m), T.cost r x := by
  unfold badRun at h
  simp only [score,sum_sub_distrib,←mul_sum,div_eq_mul_inv,←sum_mul] at h
  linarith

lemma lateRun_prob {A t : ℝ} (ha : 1 ≤ A) (ht : T.b * Real.exp (-A/2) ≤ t)
    {a n : ℕ} (han : a ≤ n)
    (i : ℕ) (x : Ω) :
    T.chance i x (T.lateRun A t i a n) * (1 - Real.exp (-t)) ≤ Real.exp (-a * t) := by
  have h : T.chance i x (T.lateRun A t i a n) ≤ ∑ m ∈ Ico a n, Real.exp (-t) ^ m := by
    refine le_trans (b := T.avg i x (fun y =>
      ∑ m ∈ Ico a n, bit (T.badRun A t i m y))) (T.avg_le _ _ fun y _ => ?_) ?_
    · by_cases h : T.lateRun A t i a n y
      · rw [bit_yes h]
        obtain ⟨m,hm,he⟩ := h
        exact (bit_yes he).symm.le.trans (single_le_sum (f := fun m => bit (T.badRun A t i m y))
          (fun _ _ => bit_nn _) hm)
      rw [bit_no h]
      exact sum_nonneg fun _ _ => bit_nn _
    · unfold avg
      rw [mean_sum]
      refine sum_le_sum fun m _ => (T.badRun_prob ha ht i m x).trans_eq ?_
      rw [←Real.exp_nat_mul, mul_neg,neg_mul]
  have ht' : 0 ≤ t := le_trans (by positivity) ht
  have hv := geom_sum_Ico_mul (Real.exp (-t)) han
  refine (mul_le_mul_of_nonneg_right h
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht')))).trans ?_
  rw [show -(a : ℝ) * t = a * -t by ring, Real.exp_nat_mul]
  linarith [show 0 ≤ Real.exp (-t)^n by positivity]

def runCost (i m : ℕ) (x : Ω) := ∑ r ∈ Ico i (i+m), T.cost r x

lemma runCost_nn (i m : ℕ) (x : Ω) : 0 ≤ T.runCost i m x :=
  sum_nonneg fun _ _ => T.cost_nn _ _

lemma runCost_cap (i m : ℕ) (x : Ω) : T.runCost i m x ≤ m := by
  refine le_trans (sum_le_sum (s := Ico i (i+m)) (fun r _ => T.cost_cap r x)) ?_
  simp

def tail (t : ℝ) (i m : ℕ) (x : Ω) : Prop :=
  T.share i (i+m) x < Real.exp (-(16*t*m))

lemma tail_surprise {t : ℝ} {i m : ℕ} {x : Ω} :
    T.tail t i m x ↔ 16 * t * m < ∑ r ∈ Ico i (i+m), T.J r x := by
  rw [tail, ←Real.log_lt_iff_lt_exp (T.share_pos _ _ _),T.surprise (Nat.le_add_right i m)]
  constructor <;> intro h <;> linarith

lemma tail_eq {t : ℝ} {i m : ℕ} {x y : Ω} (e : T.key (i+m) x = T.key (i+m) y) :
    T.tail t i m x ↔ T.tail t i m y := by
  unfold tail
  rw [T.share_eq (Nat.le_add_right i m) e]

end Tree

end SimilarityOverlap
