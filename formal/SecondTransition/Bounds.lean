import SecondTransition.Radial
import SecondTransition.Running

noncomputable section
namespace SecondTransition
open FactorialThreshold Finset
open scoped Classical

variable {w x e d p u B b β δ : ℝ} {h : ℕ}

namespace Profile

variable {I : Finset ℕ} (P : Profile I) {j : ℕ} {R M : ℝ}

/-- Every approximately maximizing row supplies a one-variable
comparison; the identity records all the spent and lost credit. -/
theorem witness (hh : 2 ≤ h) (hp : 0 ≤ p)
    (hj : j ∈ I) (hR : 0 < P.yieldAt p h j) (R : ℝ) :
    ∃ y : ℝ, 0 ≤ y ∧ y ≤ P.w j ∧ 1-P.w j=P.balance j*(1-y) ∧
      1 ≤ P.time*(1-y) ∧ 0 < P.balance j ∧ 0 < 1-price p h y ∧
      P.step*(∑ i ∈ I, P.rewards p h i) + P.step*(∑ i ∈ I, P.slack p h R j i)
        + (P.spent j-P.balance j)*P.fee p h j ≤
      (P.balance j)^2*radial p h P.time y + P.time*(R-P.yieldAt p h j) := by
  obtain ⟨y,hy,hy',hw,hc,hb,hb',h1⟩ :=
    paid_point hh hp (P.w0 j hj) (P.w1 hj) (P.capped j) (P.balance_le hj) hR
  refine ⟨y,hy,hy',hw,hc,hb,hb',?_⟩
  rw [P.accounting]
  unfold fee yieldAt
  linarith only [h1]

theorem reward_bound (hh : 2 ≤ h) (hp : 0 ≤ p) (hm : 0 ≤ M)
    (hu : ∀ w : ℝ, 0 ≤ w → w ≤ 1 → 1 ≤ P.time*(1-w) →
      0 < 1-price p h w → radial p h P.time w ≤ M) :
    P.step*(∑ i ∈ I, P.rewards p h i) ≤ M := by
  by_cases h0 : ∀ i ∈ I, P.yieldAt p h i ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos P.step_pos.le
      (sum_nonpos fun i hi => (P.row_bound hp h hi).trans (h0 i hi))).trans hm
  push Not at h0
  obtain ⟨i,hi,h₀⟩ := h0
  obtain ⟨j,hj,hR⟩ := exists_max_image I (P.yieldAt p h) ⟨i,hi⟩
  have ha := P.balance_bound hp hj hR
  obtain ⟨y,hy,hy',_,hc,hb,hb',h1⟩ :=
    paid_point hh hp (P.w0 j hj) (P.w1 hj) (P.capped j) (P.balance_le hj)
      (h₀.trans_le (hR i hi))
  apply (ha.trans h1).trans
  apply le_trans (mul_le_mul_of_nonneg_left
    (hu y hy (hy'.trans (P.w1 hj)) hc hb') (sq_nonneg _))
  exact mul_le_of_le_one_left hm (pow_le_one₀ hb.le (P.capped j))

lemma actual_bound (h : ℕ) (hi : j ∈ I) :
    P.actual h 0 j ≤ P.rewards 1 h j := by
  unfold actual rewards gain
  rw [sub_zero,max_eq_right (sub_nonneg.mpr (P.capped j)),
    gain_identity (P.total j hi),price_one,mul_one]
  have hs := terms_mono h (P.w0 j hi) (P.wx j hi)
  have ht := mul_nonneg (sub_nonneg.mpr (P.x1 hi)) (sub_nonneg.mpr hs)
  have hu := mul_le_mul_of_nonneg_left
    (le_max_right (0:ℝ) (P.balance j-tax h (P.w j))) (P.e0 j hi)
  linarith only [ht,hu]

/-- The finite c²-scale rate bound: no complementarity, endpoint
independence or a priori optimizing profile is required. -/
theorem control (hh : 2 ≤ h)
    (hu : ∀ w : ℝ, 0 ≤ w → w ≤ 1 → profit h P.time w ≤ M) :
    P.step*(∑ i ∈ I, P.actual h 0 i) ≤ M := by
  have hm := hu 0 le_rfl zero_le_one
  simp [profit,zero_pow (show h ≠ 0 by omega)] at hm
  apply (mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => P.actual_bound h hi)
    P.step_pos.le).trans
  apply P.reward_bound hh zero_le_one hm
  intro y hy hy' _ _
  rw [radial_one]
  exact hu y hy hy'

end Profile


end SecondTransition
end
