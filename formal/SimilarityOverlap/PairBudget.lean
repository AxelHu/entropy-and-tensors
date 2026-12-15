import SimilarityOverlap.Testing

/-! A single weighted close-pair statistic for each value of the digitized surprise. -/
noncomputable section
namespace SimilarityOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

namespace Band
variable {Ω K Z : Type*} [Fintype Ω] (B : Band) (T : Tree Ω K) (S : Finset ℕ)
    (R : ℕ → ℕ → Ω → Ω → Prop)

def coefficient (k : ℕ) : ℝ := (B.δ*k) * Real.exp (32*B.t*(B.a*k : ℕ))

def pairs (k : ℕ) : ℝ :=
  ∑ i ∈ S, mean T.μ fun x => T.chance i x (R i (B.a*k) x)

lemma coefficient_nn (k : ℕ) : 0 ≤ B.coefficient k := by
  have := B.base
  unfold coefficient
  positivity

lemma pairs_nn (k : ℕ) : 0 ≤ B.pairs T S R k :=
  sum_nonneg fun _ _ => mean_nn _ fun _ => T.chance_nn _ _ _

lemma pair_bound (i : ℕ) (x : Ω) :
    (B.plan T S R).pairBill B.t i x ≤
      ∑ k ∈ B.levels, B.coefficient k * T.chance i x (R i (B.a*k) x) := by
  have nn (k : ℕ) : 0 ≤ B.coefficient k * T.chance i x (R i (B.a*k) x) :=
    mul_nonneg (B.coefficient_nn k) (T.chance_nn _ _ _)
  by_cases he : 0 < (B.plan T S R).span i x
  · have hh := (B.on_iff T S R).mp he
    refine le_trans ?_ (single_le_sum (f := fun k => B.coefficient k *
      T.chance i x (R i (B.a*k) x)) (fun k _ => nn k) hh.2)
    simp only [Schedule.pairBill, Schedule.multiplier,Schedule.fee,bit_yes he,one_mul]
    simp only [plan, if_pos hh, coefficient]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (B.low _) (Real.exp_pos _).le) (T.chance_nn _ _ _)
  rw [Schedule.pairBill,Schedule.multiplier,Schedule.fee,bit_no he,zero_mul,zero_mul,zero_mul]
  exact sum_nonneg fun k _ => nn k

lemma sum_bound {N : ℕ} (hn : S ⊆ range N) :
    (∑ i ∈ range N, mean T.μ ((B.plan T S R).pairBill B.t i)) ≤
      ∑ k ∈ B.levels, B.coefficient k * B.pairs T S R k := by
  rw [←sum_subset hn (f := fun i => mean T.μ ((B.plan T S R).pairBill B.t i)) ?_]
  · refine (sum_le_sum fun i _ => mean_mono T.μ (B.pair_bound T S R i)).trans_eq ?_
    simp only [mean_sum,mean_left,pairs,mul_sum]
    rw [sum_comm]
  intro i _ hi
  refine Eq.trans (mean_eq _ (g := fun _ => (0:ℝ)) fun x _ => ?_) (mean_const _ _)
  simp [Schedule.pairBill,Schedule.multiplier,Schedule.fee,plan,hi,bit]

lemma discard_bound {N : ℕ} (hn : S ⊆ range N) :
    (∑ i ∈ S, mean T.μ (T.J i)) ≤
      (∑ i ∈ range N, mean T.μ ((B.plan T S R).fee i)) +
      Real.exp (B.δ*B.lo) * mean T.μ (T.runCost 0 N) +
      S.card * (B.δ*B.hi * Real.exp (-(B.δ*B.hi)) * T.b) := by
  have hh := sum_le_sum (s := S) fun i hi =>
    mean_mono T.μ (B.dropped T S R hi)
  simp only [mean_add,mean_left,sum_add_distrib] at hh
  refine hh.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · exact sum_le_sum_of_subset_of_nonneg hn fun i _ _ =>
      mean_nn _ fun x => mul_nonneg (bit_nn _) (T.J_nn i x)
  · rw [←mul_sum,←mean_sum T.μ S (fun x i => T.cost i x)]
    refine mul_le_mul_of_nonneg_left (mean_mono _ fun x => ?_) (Real.exp_pos _).le
    rw [Tree.runCost,Nat.zero_add,Nat.Ico_zero_eq_range]
    exact sum_le_sum_of_subset_of_nonneg hn fun i _ _ => T.cost_nn i x
  · have hp := mul_nonneg (zero_le_one.trans B.far) (Real.exp_pos (-(B.δ*B.hi))).le
    refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (T.reciprocal_mean i) hp).trans_eq ?_
    rw [sum_const,nsmul_eq_mul]


end Band

end SimilarityOverlap
