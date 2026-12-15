import SimilarityOverlap.Deviations
import SimilarityOverlap.PathCover

/-! Interpret a thick future tail inside a rare child as a charge to actual path cost. -/
noncomputable section
namespace SimilarityOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
namespace Tree
variable {Ω K Z : Type*} [Fintype Ω] (T : Tree Ω K)

def mark (A t : ℝ) (N i L : ℕ) (x : Ω) : Prop :=
  0 < L ∧ i + L ≤ N ∧ t * L ≤ A * T.runCost i L x ∧
    ∀ b, i + L ≤ b → b ≤ N →
      (∑ r ∈ Ico i b, T.J r x) ≤ (5*t+2*A) * ((b:ℝ)-i)

private lemma after {i L : ℕ} (hl : 0 < L) (f : ℕ → ℝ) :
    ∑ r ∈ Ico i (i+L), f r = f i + ∑ r ∈ Ico (i+1) (i+1+(L-1)), f r := by
  rw [show i+1+(L-1) = i+L by omega,
    ←sum_Ico_consecutive f (Nat.le_succ i) (show i+1 ≤ i+L by omega)]
  simp

lemma mark_of_good {A t : ℝ} (ha : 1 ≤ A) (ht : 0 < t)
    {N i L : ℕ} (hl : 0 < L) (hN : i+L ≤ N)
    {x : Ω} (hc : T.J i x ≤ t * L)
    (hd : T.tail t i L x)
    (he : ¬ T.lateRun A t (i+1) (L-1) N x) :
    T.mark A t N i L x := by
  have bound (m : ℕ) (hm : L-1 ≤ m) (hn : m < N) := T.goodRun_bound
    (show ¬T.badRun A t (i+1) m x from fun h => he ⟨m,mem_Ico.mpr ⟨hm,hn⟩,h⟩)
  refine ⟨hl,hN,?_,?_⟩
  · have hb := T.tail_surprise.mp hd
    rw [after hl] at hb
    unfold runCost
    rw [after hl]
    have hv := bound (L-1) le_rfl (by omega)
    rw [Nat.cast_sub hl,Nat.cast_one] at hv
    have hx := mul_nonneg (show 0 ≤ A by linarith) (T.cost_nn i x)
    nlinarith [show 0 ≤ t * L by positivity]
  · intro b hb hn
    let m := b - (i+1)
    have he' : i+1+m = b := by unfold m; omega
    have hv := bound m (by unfold m; omega) (by unfold m; omega)
    have hw := T.runCost_cap (i+1) m x
    unfold runCost at hw
    have hlin := mul_le_mul_of_nonneg_left hw (show 0 ≤ A by linarith)
    have htL := mul_le_mul_of_nonneg_left (show (L:ℝ) ≤ m+1 by
      exact_mod_cast (show L ≤ m + 1 by unfold m; omega)) ht.le
    have her : (b:ℝ)-i = m+1 := by
      have hh : (i:ℝ)+1+m = b := by exact_mod_cast he'
      linarith
    rw [her,←he',show i+1+m=i+(m+1) by omega,after (Nat.succ_pos m), Nat.succ_sub_one]
    linarith

lemma mark_pay {A t : ℝ} (ha : 1 ≤ A) (ht : 0 < t)
    (N : ℕ) (L : ℕ → ℕ) (x : Ω) :
    t * (∑ i ∈ range N, bit (T.mark A t N i (L i) x) * T.J i x) ≤
      2 * (5*t+2*A) * A * T.runCost 0 N x := by
  let M := (range N).filter fun i => T.mark A t N i (L i) x
  have h (i) (hi : i ∈ M) := (mem_filter.mp hi).2
  have hc := path_cover L (fun i => T.J i x) (fun r => A * T.cost r x)
    (5*t+2*A) t (by linarith) ht (fun _ => T.J_nn _ _)
    (fun _ => mul_nonneg (by linarith) (T.cost_nn _ _)) N M (range N) Subset.rfl
    (fun i hi => ⟨(h i hi).1, fun r hr => mem_range.mpr
      ((mem_Ico.mp hr).2.trans_le (h i hi).2.1)⟩)
    (fun i hi => by rw [←mul_sum]; exact (h i hi).2.2.1)
    (fun i hi => (h i hi).2.2.2)
  rw [←mul_sum,←mul_assoc] at hc
  simpa only [runCost,Nat.zero_add,Nat.Ico_zero_eq_range,M,sum_filter,bit,
    ite_mul,zero_mul,one_mul] using hc

lemma mark_prob {A t : ℝ} (ha : 1 ≤ A) (ht : 0 < t) (hb : T.b * Real.exp (-A/2) ≤ t)
    {N i L : ℕ} (hl : 0 < L) (hN : i+L ≤ N)
    (hL : Real.exp (-((L-1 : ℕ) : ℝ) * t) ≤ (1-Real.exp (-t))/16)
    (x : Ω) (hc : T.J i x ≤ t * L)
    (hf : 1/8 ≤ T.chance (i+1) x (T.tail t i L)) :
    1/16 ≤ T.chance (i+1) x (T.mark A t N i L) := by
  have he := T.lateRun_prob ha hb (show L-1 ≤ N by omega) (i+1) x
  have hp : 0 < 1 - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos ht))
  have hh : T.chance (i+1) x (T.lateRun A t (i+1) (L-1) N) ≤ 1/16 :=
    le_of_mul_le_mul_right (he.trans (hL.trans_eq (by ring))) hp
  have hsum : T.chance (i+1) x (T.tail t i L) ≤
      T.chance (i+1) x (T.mark A t N i L) +
      T.chance (i+1) x (T.lateRun A t (i+1) (L-1) N) := by
    unfold chance avg
    rw [←mean_add]
    refine T.avg_le _ _ fun y hy => ?_
    by_cases hr : T.lateRun A t (i+1) (L-1) N y
    · rw [bit_yes hr]
      exact (bit_cap _).trans (le_add_of_nonneg_left (bit_nn _))
    by_cases hd : T.tail t i L y
    · rw [bit_yes (T.mark_of_good ha ht hl hN ((T.J_eq hy).trans_le hc) hd hr)]
      exact (bit_cap _).trans (le_add_of_nonneg_right (bit_nn _))
    rw [bit_no hd]
    exact add_nonneg (bit_nn _) (bit_nn _)
  linarith

end Tree

end SimilarityOverlap
