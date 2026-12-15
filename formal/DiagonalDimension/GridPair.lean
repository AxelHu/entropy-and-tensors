import DiagonalDimension.ActiveWindow

/-! Matching typical mass and covering bounds at the prescribed logarithmic depth. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I] {M h : ℕ}

variable {D} {L : ℕ}
variable (H : D.Ready M h) (hM : D.LongEnough L M) (n : ℕ)

variable [LinearOrder I]

def Ready.alpha (_H : D.Ready M h) (L : ℕ) := (h:ℝ) * (D.income L - 3)
def Ready.beta (_H : D.Ready M h) (L : ℕ) := (h:ℝ) * (D.income L + D.spill + 2)

variable (hm : Monotone D.chi)
include H hM hm

lemma Ready.low_total (z : I → ℝ) :
    ((D.group H.pos).law (n*M)).mass ((H.regular L n).filter
      ((D.group H.pos).cluster D.radius (n * H.depth L) z)) ≤ Real.exp (-(n*H.alpha L)) := by
  have hw := H.window hM n
  refine le_trans ((D.group H.pos).anchor_mass (D.stage L M n) _
    (Radius.grouped D H.pos) (countdown_anti _) _ _ hw _) (Real.exp_le_exp.mpr ?_)
  have hc := H.low_cost (D.stage L M n)
  rw [D.stage_flow L hm hM] at hc
  rw [Nat.cast_mul, alpha]
  linarith only [hc,mul_le_mul_of_nonneg_left H.fee_le (Nat.cast_nonneg (α:=ℝ) n)]

lemma Ready.high_total (sep : D.Separate) :
    (((H.regular L n).image ((D.group H.pos).anchor (n * H.depth L))).card:ℝ) ≤
      rectFee I D.radius * Real.exp (n * H.beta L) := by
  refine le_trans ((D.group H.pos).anchor_count (D.stage L M n) (D.cores (D.stage L M n)) (Radius.grouped D H.pos)
    (D.cores_anti (countdown_anti _)) _ _ (H.room_nn hM n))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by unfold rectFee; positivity))
  let T := D.cores (D.stage L M n)
  have hr : (∑ i, (D.group H.pos).room T (n * H.depth L) (n*h) i) =
      (h:ℝ) * ∑ i, ((n:ℝ)*(L+2) - duration T i * D.chi i) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [room,D.group_chi,depth]
    ring
  rw [hr,beta]
  have hc := H.high_cost T
  have hh := mul_le_mul_of_nonneg_left (D.price_bound sep hm L M n hM) (Nat.cast_nonneg (α:=ℝ) h)
  unfold T at *
  linarith only [hc,hh]

end DIFS

end DiagonalDimension
