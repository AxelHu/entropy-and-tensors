import SecondTransition.Profile

noncomputable section
namespace SecondTransition
open FactorialThreshold Finset
open scoped Classical

variable {w x e d p u B b β δ : ℝ} {h : ℕ}

lemma receipts {c a A R : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hb : d+e ≤ c) (hB : d+e ≤ u) (h₁ : c*a ≤ R) (h₂ : u*A ≤ R) :
    e*a+d*A ≤ R := by
  rcases le_total A a with h|h
  · nlinarith only [h₁,mul_le_mul_of_nonneg_right h hd,mul_le_mul_of_nonneg_right hb ha]
  have hA := ha.trans h
  nlinarith only [h₂,mul_le_mul_of_nonneg_right h he,mul_le_mul_of_nonneg_right hB hA]

namespace Profile

variable {I : Finset ℕ} (P : Profile I) {i j : ℕ} {R : ℝ}

def fee (p : ℝ) (h : ℕ) (j : ℕ) := tariff p h (P.w j) (P.balance j)

def slack (p : ℝ) (h : ℕ) (R : ℝ) (j i : ℕ) :=
  R - P.rewards p h i - (if i < j then P.d i*P.fee p h j else 0)

lemma fee_nonneg (hp : 0 ≤ p) (h : ℕ) (hj : j ∈ I) :
    0 ≤ P.fee p h j :=
  add_nonneg (mul_nonneg hp (terms_nonneg h (P.w0 j hj))) (le_max_left ..)

lemma slack_nonneg (hp : 0 ≤ p) (hi : i ∈ I) (hj : j ∈ I)
    (h₁ : P.yieldAt p h i ≤ R) (h₂ : P.yieldAt p h j ≤ R) :
    0 ≤ P.slack p h R j i := by
  unfold slack
  split
  · rename_i hij
    have ho := P.order i hi j hj hij
    have hb := P.budget hi
    have ht := mul_le_mul_of_nonneg_left (terms_mono h (P.w0 j hj) ho)
      (mul_nonneg (P.d0 i hi) hp)
    unfold yieldAt rent at h₁ h₂
    have hc := receipts (le_max_left ..) (P.d0 i hi) (P.e0 i hi)
      hb (hb.trans (sub_le_sub_left ho 1)) h₁ h₂
    unfold rewards gain fee tariff
    linarith only [hc,ht]
  exact sub_nonneg.mpr (by linarith [P.row_bound hp h hi])

lemma accounting (p : ℝ) (h : ℕ) (R : ℝ) (j : ℕ) :
    P.step*(∑ i ∈ I, P.rewards p h i) + P.step*(∑ i ∈ I, P.slack p h R j i) =
    P.time*R - P.spent j*P.fee p h j := by
  unfold slack spent time
  rw [sum_sub_distrib,sum_sub_distrib,←sum_filter,←sum_mul,sum_const,nsmul_eq_mul]
  ring

theorem balance_bound (hp : 0 ≤ p) (hj : j ∈ I)
    (hR : ∀ i ∈ I, P.yieldAt p h i ≤ R) :
    P.step*(∑ i ∈ I, P.rewards p h i) ≤ P.time*R - P.balance j*P.fee p h j := by
  have hs := mul_nonneg P.step_pos.le (sum_nonneg
    (fun i hi => P.slack_nonneg hp hi hj (hR i hi) (hR j hj)))
  have hc := mul_le_mul_of_nonneg_right (show P.balance j ≤ P.spent j from min_le_right ..)
    (P.fee_nonneg hp h hj)
  linarith only [hs,hc,P.accounting p h R j]

end Profile


end SecondTransition
end
