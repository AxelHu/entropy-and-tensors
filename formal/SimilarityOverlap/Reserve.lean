import SimilarityOverlap.Reference

/-! A geometric convolution bounds the total cost of the reference-law exceptions. -/
noncomputable section
namespace SimilarityOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
namespace Tree
variable {Ω K Z : Type*} [Fintype Ω] (T : Tree Ω K)

def reserve (u : ℝ) (N i : ℕ) (x : Ω) :=
  ∑ r ∈ Ico i N, (Real.exp (-u))^(r-i) * T.cost r x

lemma reserve_nn (u : ℝ) (N i : ℕ) (x : Ω) : 0 ≤ T.reserve u N i x :=
  sum_nonneg fun r _ => mul_nonneg (by positivity) (T.cost_nn r x)

lemma reserve_step (u : ℝ) {N i : ℕ} (hi : i < N) (x : Ω) :
    T.reserve u N i x = T.cost i x + Real.exp (-u) * T.reserve u N (i+1) x := by
  unfold reserve
  rw [←sum_Ico_consecutive _ (Nat.le_succ i) hi, Nat.Ico_succ_singleton,
    sum_singleton, Nat.sub_self, pow_zero, one_mul, mul_sum]
  refine congrArg (T.cost i x + ·) (sum_congr rfl fun r hr => ?_)
  have h := (mem_Ico.mp hr).1
  rw [show r-i = r-(i+1)+1 by omega,pow_succ',mul_assoc]

lemma reserve_run {u : ℝ} (hu : 0 < u) {N i L : ℕ} (hi : i+L ≤ N) (x : Ω) :
    Real.exp (-(u*L)) * T.runCost i L x ≤ T.reserve u N i x := by
  unfold runCost reserve
  rw [mul_sum]
  have hsub : Ico i (i+L) ⊆ Ico i N :=
    fun r hr => mem_Ico.mpr ⟨(mem_Ico.mp hr).1,(mem_Ico.mp hr).2.trans_le hi⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun r _ _ => mul_nonneg (by positivity) (T.cost_nn r x)))
  refine sum_le_sum fun r hr => mul_le_mul_of_nonneg_right ?_ (T.cost_nn _ _)
  rw [←Real.exp_nat_mul, Real.exp_le_exp]
  have h := mem_Ico.mp hr
  have he : ((r-i : ℕ):ℝ) ≤ L := by exact_mod_cast (show r-i ≤ L by omega)
  linarith [mul_le_mul_of_nonneg_left he hu.le]

lemma reserve_total (u : ℝ) (N : ℕ) (x : Ω) :
    (1-Real.exp (-u)) * (∑ i ∈ range N, T.reserve u N i x) ≤ T.runCost 0 N x := by
  let f (i : ℕ) := T.reserve u N i x
  have h1 : (∑ i ∈ range N, f i) = T.runCost 0 N x +
      Real.exp (-u) * (∑ i ∈ range N, f (i+1)) := by
    unfold runCost
    rw [Nat.zero_add,Nat.Ico_zero_eq_range,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun i hi => T.reserve_step u (mem_range.mp hi) x
  have he : (∑ i ∈ range N, f (i+1)) ≤ (∑ i ∈ range N, f i) := by
    have hm := (sum_range_succ f N).symm.trans (sum_range_succ' f N)
    have h0 : f N = 0 := by simp [f,reserve]
    rw [h0, add_zero] at hm
    exact (le_add_of_nonneg_right (T.reserve_nn u N 0 x)).trans_eq hm.symm
  change (1-Real.exp (-u)) * (∑ i ∈ range N, f i) ≤ _
  linarith [mul_le_mul_of_nonneg_left he (Real.exp_pos (-u)).le]

def refBill (A u : ℝ) (N i : ℕ) (x : Ω) :=
  (T.q i x)⁻¹ * (A * T.avg i x (T.reserve u N i))

lemma refBill_nn {A : ℝ} (ha : 1 ≤ A) (u : ℝ) (N i : ℕ) (x : Ω) :
    0 ≤ T.refBill A u N i x :=
  mul_nonneg (inv_nonneg.mpr (T.q_pos _ _).le) (mul_nonneg (by linarith)
    (mean_nn _ (T.reserve_nn _ _ _)))

lemma refBill_bound {A t u : ℝ} (ha : 1 ≤ A) (ht : 0 < t)
    (hb : T.b * Real.exp (-A/2) ≤ t) (hu : 0 < u)
    {N i L : ℕ} (hi : i+L ≤ N) (hL : 32 ≤ u * L)
    (x : Ω) (hj : 2*u*L ≤ T.J i x) (hJ : T.J i x ≤ t * L)
    (h : Real.exp (-(u*L)) ≤ T.chance i x (T.tail t i L)) :
    T.J i x ≤ T.refBill A u N i x := by
  unfold refBill
  rw [le_inv_mul_iff₀ (T.q_pos _ _)]
  refine (T.reference_cost ha ht hb hL x hj hJ h).trans ?_
  rw [mul_left_comm]
  unfold avg
  rw [←mean_left]
  exact mul_le_mul_of_nonneg_left (mean_mono _ (T.reserve_run hu hi)) (by linarith)

lemma refBill_mean {A u : ℝ} (ha : 1 ≤ A) (N i : ℕ) :
    mean T.μ (T.refBill A u N i) ≤ T.b * A * mean T.μ (T.reserve u N i) := by
  rw [←T.tot i,←T.tot i (T.reserve u N i),←mean_left]
  refine mean_mono _ fun x => ?_
  have he : T.avg i x (T.refBill A u N i) =
      T.avg i x (fun y => (T.q i y)⁻¹ * (A * T.avg i x (T.reserve u N i))) :=
    T.avg_eq _ _ fun y hy => by simp only [refBill,avg,T.stable hy]
  rw [he]
  unfold avg
  rw [mean_right, mul_assoc]
  exact mul_le_mul_of_nonneg_right (T.reciprocal i x)
    (mul_nonneg (by linarith) (mean_nn _ (T.reserve_nn _ _ _)))

theorem refBill_sum {A u : ℝ} (ha : 1 ≤ A) (hu : 0 < u) (N : ℕ) :
    (∑ i ∈ range N, mean T.μ (T.refBill A u N i)) ≤
      T.b * A * ((1-Real.exp (-u))⁻¹ * mean T.μ (T.runCost 0 N)) := by
  refine (sum_le_sum fun i _ => T.refBill_mean (u := u) ha N i).trans ?_
  rw [←mul_sum,←mean_sum T.μ (range N) (fun x i => T.reserve u N i x)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) (by linarith))
  have hp := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hu))
  rw [le_inv_mul_iff₀ hp,←mean_left]
  exact mean_mono _ fun x => T.reserve_total u N x

end Tree

end SimilarityOverlap
