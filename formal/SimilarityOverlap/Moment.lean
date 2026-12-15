import SimilarityOverlap.Branch

/-! Exponential moments without a lower bound on nonzero transition probabilities. -/
noncomputable section
namespace SimilarityOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
namespace Tree
variable {Ω K Z : Type*} [Fintype Ω] (T : Tree Ω K)

private lemma mgf_point {A p : ℝ} (ha : 1 ≤ A) (hp : 0 < p) (hc : p ≤ 1) :
    p * Real.exp (-Real.log p / 2 - A * (1-p)) ≤ p + Real.exp (-A/2) := by
  rcases le_total (1/2 : ℝ) p with h | h
  · have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
    rw [Real.log_inv,inv_eq_one_div] at he
    have hi : 1 / p ≤ 2 * (1-p) + 1 := by
      rw [div_le_iff₀ hp]
      nlinarith
    have hl : -Real.log p / 2 - A * (1-p) ≤ 0 := by nlinarith
    have hm := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hl) hp.le
    linarith [Real.exp_pos (-A/2)]
  · have ht : p * Real.exp (-Real.log p / 2 - A * (1-p)) =
        Real.exp (Real.log p + (-Real.log p / 2 - A * (1-p))) := by
      rw [Real.exp_add,Real.exp_log hp]
    rw [ht]
    refine le_trans (b := Real.exp (-A/2)) (Real.exp_le_exp.mpr ?_) (le_add_of_nonneg_left hp.le)
    nlinarith [Real.log_nonpos hp.le hc]

def score (A : ℝ) (i : ℕ) (x : Ω) := T.J i x / 2 - A * T.cost i x

lemma mgf {A t : ℝ} (ha : 1 ≤ A) (ht : T.b * Real.exp (-A/2) ≤ t)
    (i : ℕ) (x : Ω) :
    T.avg i x (fun y => Real.exp (T.score A i y)) ≤ Real.exp t := by
  let ν := T.cond i x
  let k := T.key (i+1)
  let g := fun z => Real.exp (-Real.log (prob ν k z) / 2 - A * (1 - prob ν k z))
  let S := (cell (T.key i) x).image k
  have hpos (z) (hz : 0 < prob ν k z) : z ∈ S := by
    obtain ⟨y,hy,he⟩ := prob_of_pos ν hz
    exact mem_image.mpr ⟨y,mem_cell.mpr (T.supp.mp hy),he⟩
  have he : T.avg i x (fun y => Real.exp (T.score A i y)) =
      mean ν (fun y => g (k y)) := by
    refine T.avg_eq i x fun y hy => ?_
    simp only [score,J,cost,q,share,T.stable hy,ν,g,k]
  rw [he,source_sum]
  let w := fun z => if z ∈ S then Real.exp (-A/2) else 0
  have hb : (∑ z ∈ univ.image k, w z) ≤ t := by
    have sub : S ⊆ univ.image k := image_mono k (subset_univ _)
    simp only [w,←sum_filter,filter_mem_eq_inter, inter_eq_right.mpr sub, sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (T.arity i x))
      (Real.exp_pos _).le).trans ht
  have hf (z : K) : prob ν k z * g z ≤ prob ν k z + w z := by
    rcases (prob_ge ν k z).eq_or_lt with ez | hz
    · simp only [←ez,zero_mul,zero_add,w]; split <;> positivity
    simp only [w,if_pos (hpos z hz)]
    exact mgf_point ha hz (m_cap _ _)
  refine (sum_le_sum (fun z _ => hf z)).trans ?_
  rw [sum_add_distrib,prob_sum]
  linarith [Real.add_one_le_exp t]

lemma score_const (A : ℝ) {i j : ℕ} (h : j < i) {x y : Ω}
    (he : T.key i x = T.key i y) : T.score A j x = T.score A j y := by
  have h' := T.refines (j+1) i h _ _ he
  rw [score,score,T.J_eq h',cost,cost,T.q_eq h']

lemma mgf_sum {A t : ℝ} (ha : 1 ≤ A) (ht : T.b * Real.exp (-A/2) ≤ t)
    (i m : ℕ) (x : Ω) :
    T.avg i x (fun y => Real.exp (∑ r ∈ Ico i (i+m), T.score A r y)) ≤
          Real.exp (m * t) := by
  induction m with
  | zero => simp [avg]
  | succ m ih =>
    let f (y : Ω) := Real.exp (∑ r ∈ Ico i (i+m), T.score A r y)
    let g (y : Ω) := Real.exp (T.score A (i+m) y)
    have hf (y z : Ω) (he : T.key (i+m) y = T.key (i+m) z) : f y = f z := by
      exact congrArg Real.exp (sum_congr rfl fun r hr =>
        T.score_const A (mem_Ico.mp hr).2 he)
    simp_rw [Nat.add_succ,sum_Ico_succ_top (Nat.le_add_right i m),Real.exp_add]
    rw [T.avg_pull (Nat.le_add_right i m) _ f g hf]
    refine (T.avg_le i x (g := fun y => f y * Real.exp t)
      (fun y _ => mul_le_mul_of_nonneg_left (T.mgf ha ht _ y) (Real.exp_pos _).le)).trans ?_
    unfold avg
    rw [mean_right,Nat.cast_succ,add_mul,one_mul,Real.exp_add]
    exact mul_le_mul_of_nonneg_right ih (Real.exp_pos t).le

end Tree

end SimilarityOverlap
