import SimilarityDimension.Slips

/-! Normalization along each coding and the exact law after appending independent letters. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Real
variable {k : ℕ} {t K : ℝ}

variable {N M : ℕ}

def advanced (i : Fin (N+1)) (w : Draw A N M × W A n) := pad (D.stamp i w.1) w.2

lemma slice_identity (K : ℝ) (i : Fin (N+1)) (hn : N+M+1 ≤ n) (f : W A n → ℝ) :
    mean (indep (D.cards N M) (D.law n)) (fun w => D.slip K i w.1 * f (D.advanced i w)) =
      mean (D.law n) (fun z => (D.meterStep M K z (i.val+1)-D.meterStep M K z i.val) * f z) := by
  have he : maps (indep (D.cards N M) (D.law n)) (D.law n) (D.advanced i) :=
    (maps_pair _ _ (D.maps_stamp i M) (maps_id _)).action
      (maps_pad D.dummy D.μ (by omega : i.val+M+1 ≤ n))
  rw [←he]
  refine mean_eq _ fun w _ => ?_
  rw [D.slip_pad K i w.1 w.2 hn]
  rfl

lemma steps_total (h₁ : M*D.high ≤ K) (h₂ : K+2*D.high ≤ N*D.low) (z : W A n) :
    ∑ i : Fin (N+1), (D.meterStep M K z (i.val+1)-D.meterStep M K z i.val) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => D.meterStep M K z (i+1)-D.meterStep M K z i),
    sum_range_sub]
  have hw : D.meterStep M K z 0 = 0 := by
    refine D.ramp_lo ((D.le_high _).trans ?_)
    simpa using h₁
  rw [hw,sub_zero]
  refine D.ramp_hi (h₂.trans (le_trans ?_ (D.low_le _)))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show N ≤ N+1+M by omega)) D.low_pos.le

theorem fill_identity (h₁ : M*D.high ≤ K) (h₂ : K+2*D.high ≤ N*D.low)
    (hn : N+M+1 ≤ n) (f : W A n → ℝ) :
    ∑ i : Fin (N+1), mean (indep (D.cards N M) (D.law n))
      (fun w => D.slip K i w.1 * f (D.advanced i w)) = mean (D.law n) f := by
  simp_rw [fun i => D.slice_identity K i hn f]
  rw [←mean_sum]
  exact mean_eq _ fun z _ => by rw [←sum_mul,D.steps_total h₁ h₂,one_mul]

def stopping (h₁ : M*D.high ≤ K) (h₂ : K+2*D.high ≤ N*D.low) :
    Tickets (D.cards N M) (Fin (N+1)) where
  v := D.slip K
  nn i w := D.ticket_nn _ _ _
  total := by
    have h := D.fill_identity h₁ h₂ le_rfl (fun _ => 1)
    simp only [mean_const,mul_one] at h
    exact (sum_congr rfl (fun i _ =>
      (maps_fst (D.cards N M) (D.law (N+M+1)) (D.slip K i)).symm)).trans h

def filled (w : Slips A N M × W A n) := D.advanced w.1.1 (w.1.2,w.2)

theorem maps_filled (h₁ : M*D.high ≤ K) (h₂ : K+2*D.high ≤ N*D.low)
    (hn : N+M+1 ≤ n) :
    maps (indep (D.stopping h₁ h₂).law (D.law n)) (D.law n) D.filled := by
  intro f
  rw [Tickets.calc_extra]
  exact D.fill_identity h₁ h₂ hn f

end SIFS

end SimilarityDimension
