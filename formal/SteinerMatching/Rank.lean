import SteinerMatching.Moment
import SteinerMatching.Denial

/-! Dimension from the covariance rank. The strict version also covers zero total price. -/
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace SteinerMatching
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 1400000

lemma strict_payment {d z v b T : ℝ} (hd : 0 < d) (hz : z ≤ 5/18)
    (hv : bill d z < v) (hr : v^2 ≤ d*b) (ht : T ≤ 2*(1-(v-1)^2-b)) :
    T < (8-4*z)*bill d z*z := by
  have he : (d+1)*bill d z = 2*d*(1-z)^2 := by
    unfold bill
    rw [← mul_assoc,mul_div_cancel₀ _ (show d+1 ≠ 0 by positivity)]
  have ha : d < (d+1)*bill d z := by
    rw [he]
    nlinarith only [mul_pos hd (show 0 < 2*(1-z)^2-1 by nlinarith)]
  have hp := mul_pos (sub_pos.mpr hv) (show 0 < (d+1)*(v+bill d z)-2*d by
    linarith only [ha,mul_lt_mul_of_pos_left hv (show 0 < d+1 by positivity)])
  apply lt_of_mul_lt_mul_left _ hd.le
  linarith only [hp,hr,mul_le_mul_of_nonneg_left ht hd.le,
    congrArg (fun x => x*bill d z) he]

variable [Fintype ι] [DecidableEq ι]
namespace Table
local notation "k" => (Fintype.card ι : ℝ)
local notation "d" => (finrank ℝ E : ℝ)
variable (a : Table ι)

lemma recenter (p : ι → E) (hk : 0 < k) :
    ∃ q : E, ∑ i, (a.r i)⁻¹ • (p i-q) = 0 := by
  have hW := (sq_pos_of_pos hk).trans_le a.W_lower
  let u := ∑ i, (a.r i)⁻¹ • p i
  refine ⟨a.W⁻¹ • u, ?_⟩
  simp only [smul_sub, sum_sub_distrib, ← sum_smul]
  change u-a.W • a.W⁻¹ • u = 0
  rw [smul_inv_smul₀ hW.ne',sub_self]

variable [FiniteDimensional ℝ E]
lemma payment (p : ι → E) (hk : 0 < k) (hd : 0 < d)
    (hx : ∀ i j, a.x i j = dist (p i) (p j)) (hz : a.Z ≤ 5/18)
    (hcost : ∀ u : E, factor d*(1-a.Z) < ∑ i, dist (p i) u) :
    bill d a.Z*a.W ≤ a.variance ∧
    (∑ s, a.z s*cross s a.g) < (8-4*a.Z)*bill d a.Z*a.Z := by
  obtain ⟨q,hq⟩ := a.recenter p hk
  let y := fun i => p i-q
  let w := fun i => (a.r i)⁻¹
  have hl : ∀ i j, a.x i j = dist (y i) (y j) := by
    intro i j
    simp only [y,hx,dist_eq_norm, sub_sub_sub_cancel_right]
  have hv : bill d a.Z < quad w y := by
    rw [bill_factor hd.le]
    refine lt_of_lt_of_le ?_ (centered_cost a.pos a.norm y)
    have hm := hcost q
    simp only [dist_eq_norm] at hm
    exact pow_lt_pow_left₀ hm (mul_nonneg (factor_pos hd).le (by linarith)) (by norm_num)
  constructor
  · have he : a.variance = quad w y*a.W := by
      unfold variance
      simp_rw [hl]
      exact centered_first hq
    rw [he]
    exact mul_le_mul_of_nonneg_right hv.le ((sq_nonneg _).trans a.W_lower)
  have hs := a.g_total
  simp_rw [hl] at hs
  have ht := hs.trans (centered_second a.pos a.norm hq)
  have hr := trace_rank (stdOrthonormalBasis ℝ E) w y
  rw [Fintype.card_fin] at hr
  exact strict_payment hd hz hv hr ht

end Table
end SteinerMatching
