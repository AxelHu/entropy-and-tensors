import SecondTransition.AnchorLoss

noncomputable section
namespace SecondTransition
open FactorialThreshold Finset
open scoped Classical

variable {w x e d p u B b β δ : ℝ} {h : ℕ}

lemma strict_terms (hw : 0 ≤ w) (hx : w ≤ x) (hh : 0 < h) :
    x-w ≤ terms x h - terms w h := by
  induction h,hh using Nat.le_induction with
  | base => simp [terms]
  | succ n _ ih =>
    rw [terms,terms]
    linarith only [ih,pow_le_pow_left₀ hw hx (n+1)]

namespace Profile

variable {I : Finset ℕ} (P : Profile I) {i j : ℕ} {R : ℝ}

def newLoss (R : ℝ) (j i : ℕ) :=
  P.d i * (if i < j then P.w i-P.w j else R)

lemma newLoss_nonneg (hR : 0 ≤ R) (hi : i ∈ I) (hj : j ∈ I) :
    0 ≤ P.newLoss R j i := by
  unfold newLoss
  apply mul_nonneg (P.d0 i hi)
  split
  · exact sub_nonneg.mpr (P.order i hi j hj ‹_›)
  exact hR

theorem row_loss (hh : 0 < h) (hi : i ∈ I) (hj : j ∈ I)
    (hR : ∀ a ∈ I, P.yieldAt 1 h a ≤ R) :
    R*(P.x i-P.w i) + P.e i*(R-P.yieldAt 1 h i) + P.newLoss R j i ≤
      P.slack 1 h R j i := by
  have h₁ := hR i hi
  have h₂ := hR j hj
  unfold yieldAt rent at h₁ h₂
  have he := P.e0 i hi
  have hd := P.d0 i hi
  have hb := P.budget hi
  have ha := congrArg (R*·) (P.total i hi)
  unfold slack rewards gain fee tariff newLoss yieldAt rent
  split
  · rename_i hij
    have ho := P.order i hi j hj hij
    have hc := receipts (le_max_left ..) hd he hb (hb.trans (sub_le_sub_left ho 1)) h₁ h₂
    have hu := mul_le_mul_of_nonneg_left (strict_terms (P.w0 j hj) ho hh) hd
    have hq := (mul_le_mul_of_nonneg_right (sub_le_sub_left ho 1)
      (le_max_left 0 (P.balance j-price 1 h (P.w j)))).trans h₂
    linarith only [ha,hu,mul_le_mul_of_nonneg_left hc (P.w0 i hi),
      mul_le_mul_of_nonneg_left hq hd]
  have hg := (mul_le_mul_of_nonneg_right (show P.e i ≤ 1-P.w i by linarith only [hb,hd])
    (le_max_left ..)).trans h₁
  linarith only [ha,mul_le_mul_of_nonneg_left hg (P.w0 i hi),
    mul_nonneg hd (terms_nonneg h (P.w0 i hi))]

lemma row_upper (hh : 2 ≤ h) (hi : i ∈ I) :
    P.yieldAt 1 h i ≤ 1 := by
  have hh' := price_floor hh (P.w0 i hi) (P.w1 hi) zero_le_one
  have ht : P.balance i-price 1 h (P.w i) ≤ 1 :=
    by linarith only [P.capped i,hh',P.w1 hi]
  unfold yieldAt rent
  exact (mul_le_of_le_one_right (sub_nonneg.mpr (P.w1 hi)) (max_le zero_le_one ht)).trans
    (by linarith only [P.w0 i hi])


lemma cutoff (hh : 2 ≤ h) (hi : i ∈ I) :
    max 0 (P.balance i-price 1 h (P.w i)) ≤ 1 := by
  have ha := price_floor hh (P.w0 i hi) (P.w1 hi) zero_le_one
  exact max_le zero_le_one (by linarith only [ha,P.w1 hi,P.capped i])

lemma residual (hh : 2 ≤ h) (hi : i ∈ I) (hj : j ∈ I) :
    R ≤ P.slack 1 h R j i + (P.e i+P.d i) := by
  have hd := P.d0 i hi
  have he := mul_le_of_le_one_right (P.e0 i hi) (P.cutoff hh hi)
  unfold slack rewards gain fee tariff
  split
  · rename_i hij
    have ht := terms_mono h (P.w0 j hj) (P.order i hi j hj hij)
    linarith only [he,mul_le_mul_of_nonneg_left ht hd,
      mul_le_of_le_one_right hd (P.cutoff hh hj)]
  linarith only [he,mul_nonneg hd (terms_nonneg h (P.w0 i hi)),hd]

end Profile

end SecondTransition
end
