import SimilarityOverlap.Schedule

/-! One observation pays for every admissibly scheduled rare branch, except for two costs from the path and one close-pair cost. -/
noncomputable section
namespace SimilarityOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
variable {Ω K Z : Type*} [Fintype Ω]
namespace Schedule
variable {T : Tree Ω K} (D : Schedule T)

/-- The normalization uses natural logarithms. The future tail starts at
surprise 16 t L; nearby alternatives get weight exp (32 t L). -/
structure Valid (O : Ω → Z) (A t u : ℝ) (N : ℕ) : Prop where
  large : 1 ≤ A
  rate : 0 < t
  pay : 0 < u
  gap : u ≤ t
  moment : T.b * Real.exp (-A/2) ≤ t
  fits : ∀ i < N, ∀ x, 0 < D.span i x → i + D.span i x ≤ N
  long : ∀ i < N, ∀ x, 0 < D.span i x → 32 ≤ u * D.span i x
  decay : ∀ i < N, ∀ x, 0 < D.span i x →
    Real.exp (-((D.span i x - 1 : ℕ) : ℝ) * t) ≤ (1 - Real.exp (-t))/16
  small : ∀ i < N, ∀ x, 0 < D.span i x → 2*u*D.span i x ≤ T.J i x
  big : ∀ i < N, ∀ x, 0 < D.span i x → T.J i x ≤ t*D.span i x
  test : ∀ i < N, ∀ x, 0 < D.span i x →
    Nonempty (T.Tests O (D.R i (D.span i x)) t i (D.span i x) x)

variable {D} {O : Ω → Z} {A t u : ℝ} {N : ℕ}

lemma pointwise (h : D.Valid O A t u N) (i : ℕ) (hi : i < N) (x : Ω) :
    D.fee i x ≤ (6*t/u) * T.gain O i x + 16 * D.frequentBill A t N i x +
             T.refBill A u N i x + D.nearBill t i x := by
  have ht := h.rate
  have hu := h.pay
  have ha := h.large
  have hp := mul_nonneg (show 0 ≤ 6*t/u by positivity) (T.gain_nn O i x)
  have hf := mul_nonneg (show 0 ≤ (16:ℝ) by norm_num) (D.frequent_nn A t N i x)
  have hr := T.refBill_nn ha u N i x
  have hn := D.near_nn t i x
  by_cases hl : 0 < D.span i x
  swap
  · rw [fee, bit_no hl,zero_mul]
    linarith
  rw [fee,bit_yes hl,one_mul]
  have fit := h.fits i hi x hl
  have rate := h.long i hi x hl
  have hq := h.small i hi x hl
  have hJ := h.big i hi x hl
  rcases le_total (1/8 : ℝ) (T.chance (i+1) x (T.tail t i (D.span i x))) with hk | hk
  · have hh := T.mark_prob ha ht h.moment hl fit (h.decay i hi x hl) x hJ hk
    have hg := mul_le_mul_of_nonneg_left hh (T.J_nn i x)
    unfold frequentBill
    linarith
  rcases le_total (Real.exp (-(u * D.span i x))) (T.chance i x (T.tail t i (D.span i x)))
      with hv | hv
  · have hh := T.refBill_bound ha ht h.moment hu fit rate x hq hJ hv
    linarith
  rcases le_total (Real.exp (-(32*t*D.span i x))) (T.risk i x (D.R i (D.span i x)))
      with hw | hw
  · have hh := mul_le_mul_of_nonneg_left hw
      (mul_nonneg (T.J_nn i x) (Real.exp_pos (32*t*D.span i x)).le)
    rw [mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one] at hh
    rw [nearBill,multiplier,fee,bit_yes hl,one_mul]
    linarith
  obtain ⟨obs⟩ := h.test i hi x hl
  have hh := obs.detect rate h.gap hl (by linarith) hk hv hw
  have hg : T.J i x ≤ 6*t/u * T.gain O i x := by
    refine hJ.trans ?_
    rw [div_mul_eq_mul_div,le_div_iff₀ hu]
    linarith [mul_le_mul_of_nonneg_left hh ht.le]
  linarith

lemma charge (h : D.Valid O A t u N) :
    (∑ i ∈ range N, mean T.μ (D.fee i)) ≤
      6*t/u * (CE T.μ (T.key 0) O - CE T.μ (T.key N) O) +
      (32 * (5*t+2*A) * A / t + T.b * A / (1-Real.exp (-u))) *
        mean T.μ (T.runCost 0 N) +
      ∑ i ∈ range N, mean T.μ (D.pairBill t i) := by
  have hh := sum_le_sum (s := range N) fun i hi =>
    mean_mono T.μ (fun x => pointwise h i (mem_range.mp hi) x)
  simp only [mean_add,mean_left,D.near_mean,sum_add_distrib,←mul_sum,T.total_gain] at hh
  have hf := D.frequent_sum h.large h.rate N
  have hr := T.refBill_sum h.large h.pay N
  refine hh.trans ?_
  simp only [div_eq_mul_inv]
  linarith

end Schedule

end SimilarityOverlap
