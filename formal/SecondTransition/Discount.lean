import SecondTransition.Bounds

noncomputable section
namespace SecondTransition
open FactorialThreshold Finset
open scoped Classical

variable {w x e d p u B b β δ : ℝ} {h : ℕ}

def covered (h : ℕ) (b : ℝ) :=
  ∀ y : ℝ, 0 ≤ y → y ≤ 1 → profit h b y ≤ 0

lemma allowance (hβ : 0 ≤ β) (hb : β < b) :
    ∃ p : ℝ, 3/4 ≤ p ∧ p < 1 ∧ β*(p+(1-p)*b) ≤ b*p := by
  let r := 4*(b+β*b)
  have hu : 0 < b := hβ.trans_lt hb
  have hr : 0 < r := by unfold r; positivity
  refine ⟨1-(b-β)/r,?_,by linarith only [div_pos (sub_pos.mpr hb) hr],?_⟩
  · have hv : (b-β)/r ≤ 1/4 := by
      apply (div_le_iff₀ hr).mpr
      unfold r
      linarith [mul_nonneg hβ hu.le]
    linarith only [hv]
  let z := (b-β)/r
  have hv : z*r=b-β := div_mul_cancel₀ _ hr.ne'
  have hz : 0 ≤ z := (div_pos (sub_pos.mpr hb) hr).le
  unfold r at hv
  change β*(1-z + (1-(1-z))*b) ≤ b*(1-z)
  linarith only [hv,mul_nonneg hβ hz,hb]

lemma discounted_profit (hh : 2 ≤ h) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hb : 0 < b) (hβ : 0 ≤ β) (hc : β ≤ b)
    (ha : β*(p+(1-p)*b) ≤ b*p)
    (h0 : covered h b) (hw : 0 ≤ w) (hw' : w ≤ 1) (ht : 0 < 1-price p h w) :
    radial p h β w ≤ 0 := by
  have hf := h0 w hw hw'
  rw [profit_identity] at hf
  have h1 : (b*(1-w)-1)*w ≤ b*terms w h := by
    linarith only [mul_le_mul_of_nonneg_left (terms_first hw (show 0 < h by omega)) hb.le,
      mul_nonneg hb.le (sq_nonneg w),hw]
  have h2 : (b*(1-w)-1)*(1-price p h w) ≤ (p+(1-p)*b)*terms w h := by
    unfold price
    linarith only [mul_nonpos_of_nonneg_of_nonpos hp hf,
      mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hp')]
  have h3 := mul_le_mul_of_nonneg_right
    (show b*(β*(1-w)-1) ≤ β*(b*(1-w)-1) by linarith only [hc]) ht.le
  unfold radial
  apply nonpos_of_mul_nonpos_right _ hb
  linarith only [h3,mul_le_mul_of_nonneg_left h2 hβ,
    mul_le_mul_of_nonneg_right ha (terms_nonneg h hw)]

namespace Profile

variable {I : Finset ℕ} (P : Profile I)

lemma total_discount (hh : 2 ≤ h) (hp : 3/4 ≤ p) (hp' : p ≤ 1)
    (hb : β < b) (ht : P.time ≤ β) (ha : β*(p+(1-p)*b) ≤ b*p)
    (hc : covered h b) :
    P.step*(∑ i ∈ I, P.rewards p h i) ≤ 0 := by
  have hs := P.time_nonneg
  have h0 := (hs.trans ht).trans_lt hb
  have hp0 : 0 ≤ p := by linarith only [hp]
  apply P.reward_bound hh hp0 le_rfl
  intro y hy hy' _ hq
  apply discounted_profit hh hp0 hp' h0 hs (ht.trans hb.le) _ hc hy hy' hq
  exact (mul_le_mul_of_nonneg_right ht
    (add_nonneg hp0 (mul_nonneg (sub_nonneg.mpr hp') h0.le))).trans ha

end Profile


end SecondTransition
end
