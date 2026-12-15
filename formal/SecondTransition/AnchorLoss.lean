import SecondTransition.Optimum

noncomputable section
namespace SecondTransition
open FactorialThreshold Finset
open scoped Classical

variable {w x e d p u B b β δ : ℝ} {h : ℕ}

variable {y z M F : ℝ}

lemma sq_pair (u v : ℝ) : (u+v)^2 ≤ 2*u^2+2*v^2 := by linarith [sq_nonneg (u-v)]

lemma scaled_loss (hz : 0 ≤ z) (hz' : z ≤ 1) (hB : 0 ≤ B) (hB' : B ≤ 1)
    (hw : 1-w = B*(1-y)) (hm : 0 ≤ M) (hf : M*(y-z)^2 ≤ M-F) :
    M*((1-B)+(w-z)^2) ≤ 3*(M-B^2*F) := by
  have h0 := sq_pair ((1-B)*(1-z)) (B*(y-z))
  rw [show (1-B)*(1-z)+B*(y-z) = w-z by linarith only [hw],mul_pow,mul_pow B] at h0
  have h1 := mul_le_of_le_one_right (sq_nonneg (1-B))
    (pow_le_one₀ (sub_nonneg.mpr hz') (show 1-z ≤ 1 by linarith) (n := 2))
  have h2 : (1-B)+(w-z)^2 ≤ 3*(1-B^2)+3*B^2*(y-z)^2 := by
    linarith only [h0,h1,mul_nonneg hB (sub_nonneg.mpr hB'),mul_nonneg (sq_nonneg B) (sq_nonneg (y-z))]
  linarith only [mul_le_mul_of_nonneg_left hf (sq_nonneg B),mul_le_mul_of_nonneg_left h2 hm]

namespace Profile

variable {I : Finset ℕ} (P : Profile I) {j : ℕ} {R : ℝ}

def revenue (h : ℕ) := P.step * ∑ i ∈ I, P.rewards 1 h i

lemma balance_nonneg (i : ℕ) : 0 ≤ P.balance i :=
  le_min zero_le_one (mul_nonneg P.step_pos.le
    (sum_nonneg fun _ hi => P.d0 _ (mem_filter.mp hi).1))

lemma revenue_le (hR : ∀ i ∈ I, P.yieldAt 1 h i ≤ R) :
    P.revenue h ≤ P.time*R := by
  have ht := mul_le_mul_of_nonneg_left
    (sum_le_sum fun i hi => (P.row_bound zero_le_one h hi).trans (hR i hi)) P.step_pos.le
  dsimp only [revenue,time]
  rw [sum_const,nsmul_eq_mul,←mul_assoc] at ht
  exact ht

lemma peak_bound (hh : 2 ≤ h) (T : Peak h P.time z) :
    P.revenue h ≤ profit h P.time z := by
  apply P.reward_bound hh zero_le_one T.winning.le
  intro y hy _ _ _
  rw [radial_one]
  exact T.upper hy

theorem anchor_loss (hh : 2 ≤ h) (T : Peak h P.time z) (hj : j ∈ I)
    (hR : ∀ i ∈ I, P.yieldAt 1 h i ≤ R) :
    profit h P.time z*((1-P.balance j)+(P.w j-z)^2) ≤
    3*(profit h P.time z-P.revenue h + P.time*(R-P.yieldAt 1 h j)) := by
  rcases (P.rent_nonneg 1 h hj).eq_or_lt with he | he
  · have hl : (P.w j-z)^2 ≤ 1 :=
      by
        linarith only [mul_nonneg (show 0 ≤ 1+(P.w j-z) by linarith [P.w0 j hj,T.one]) (show 0 ≤ 1-(P.w j-z) by linarith [P.w1 hj,T.pos])]
    rw [←he]
    have hv := mul_le_mul_of_nonneg_left
      (show 1-P.balance j+(P.w j-z)^2 ≤ 3 by linarith [P.balance_nonneg j]) T.winning.le
    linarith only [hv,P.revenue_le hR]
  obtain ⟨y,hy,_,hw,_,hb,_,hc⟩ :=
    paid_point hh zero_le_one (P.w0 j hj) (P.w1 hj) (P.capped j) (P.balance_le hj) he
  rw [radial_one] at hc
  have ht := scaled_loss T.pos.le T.one.le hb.le (P.capped j) hw T.winning.le (T.bounds y hy)
  have hu := P.balance_bound zero_le_one hj hR
  unfold revenue
  unfold fee at hu
  unfold yieldAt
  linarith only [ht,hc,hu]

end Profile


end SecondTransition
end
