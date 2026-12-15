import RealOverlap.Predictor
import RealOverlap.Tail
import PadicOverlap.RootBound

/-! Normalized two-sided weights convert threshold forecasting into square-root odds. -/
noncomputable section
namespace RealOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

/-- The weights for a positive answer and for a negative answer are
products of the corresponding two marginal probabilities. -/
def hit (p q : ℝ) := p*q / (p*q + (1-p)*(1-q))

def vote (p q : ℝ) (b : Bool) := if b then hit p q else hit (1-p) (1-q)

lemma hit_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hp' : p ≤ 1) (hq' : q ≤ 1) :
    0 < hit p q := by
  unfold hit
  exact div_pos (mul_pos hp hq)
    (add_pos_of_pos_of_nonneg (mul_pos hp hq)
      (mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hq')))

lemma hit_nn {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hp' : p ≤ 1) (hq' : q ≤ 1) :
    0 ≤ hit p q := by
  unfold hit
  exact div_nonneg (mul_nonneg hp hq)
    (add_nonneg (mul_nonneg hp hq)
      (mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hq')))

lemma vote_nn {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hp' : p ≤ 1) (hq' : q ≤ 1)
    (b : Bool) : 0 ≤ vote p q b := by
  cases b
  · exact hit_nn (sub_nonneg.mpr hp') (sub_nonneg.mpr hq') (by linarith) (by linarith)
  · exact hit_nn hp hq hp' hq'

lemma vote_sum (p q : ℝ) : (∑ b, vote p q b) ≤ 1 := by
  rw [Fintype.sum_bool]
  simp only [vote, if_true, Bool.false_eq_true, if_false, hit, sub_sub_cancel]
  rw [add_comm ((1-p)*(1-q)), ← add_div]
  exact div_self_le_one _

lemma hit_loss {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hp' : p ≤ 1) (hq' : q ≤ 1) :
    -Real.log (hit p q) ≤ 2 * rootOdds p * rootOdds q := by
  have hb := mul_pos hp hq
  have hc := mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hq')
  have hr := log_ratio_sum (add_pos_of_pos_of_nonneg hb hc) hb
    (fun _ : Unit => (1-p)*(1-q)) (fun _ => hc) (by simp)
  simp only [Fintype.sum_unique] at hr
  rw [show (1-p)*(1-q)/(p*q) = ((1-p)/p)*((1-q)/q) by ring,
    Real.sqrt_mul (div_nonneg (sub_nonneg.mpr hp') hp.le)] at hr
  rw [hit, ← Real.log_inv, inv_div, mul_assoc]
  exact hr

end RealOverlap
