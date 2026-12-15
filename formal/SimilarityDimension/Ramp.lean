import SimilarityDimension.Speed

/-! Use a soft threshold for the stop; any chosen last letter may then have positive weight. -/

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

def ramp (K v : ℝ) := min (max ((v-K)/(2*D.high)) 0) 1

lemma ramp_lo {v : ℝ} (h : v ≤ K) : D.ramp K v = 0 := by
  unfold ramp
  rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h)
    (mul_nonneg (by norm_num) D.high_pos.le)),min_eq_left zero_le_one]

lemma ramp_hi {v : ℝ} (h : K+2*D.high ≤ v) : D.ramp K v = 1 := by
  exact min_eq_right (le_max_of_le_left ((le_div_iff₀ (by linarith [D.high_pos])).mpr (by linarith)))

lemma ramp_mid {v : ℝ} (h : K ≤ v) (e : v ≤ K+2*D.high) :
    D.ramp K v = (v-K)/(2*D.high) := by
  have hp : 0 < 2*D.high := by linarith [D.high_pos]
  unfold ramp
  rw [max_eq_left (div_nonneg (sub_nonneg.mpr h) hp.le),
    min_eq_left ((div_le_iff₀ hp).mpr (by linarith))]

lemma ramp_mono (K : ℝ) : Monotone (D.ramp K) := by
  intro x y h
  have hm : 0 ≤ 2*D.high := by linarith [D.high_pos]
  exact min_le_min (max_le_max (div_le_div_of_nonneg_right (by linarith) hm) le_rfl) le_rfl

def ticket (K u v : ℝ) := D.ramp K (u+v) - D.ramp K u
def rebate := D.low / (2*D.high)

lemma rebate_pos : 0 < D.rebate := div_pos D.low_pos (by linarith [D.high_pos])

lemma ticket_nn (K u : ℝ) (x : W A 1) : 0 ≤ D.ticket K u (D.ell x) :=
  sub_nonneg.mpr (D.ramp_mono K (le_add_of_nonneg_right (D.ell_nn x)))

lemma ticket_pos {u : ℝ} (x : W A 1) (h : 0 < D.ticket K u (D.ell x)) :
    K < u + D.ell x ∧ u + D.ell x < K+3*D.high := by
  rw [ticket,sub_pos] at h
  have he : D.ell x ≤ D.high := by simpa using D.le_high x
  constructor
  · by_contra! hu
    rw [D.ramp_lo hu] at h
    exact h.not_ge (le_min (le_max_right _ _) zero_le_one)
  by_contra! hu
  rw [D.ramp_hi (by linarith : K+2*D.high ≤ u)] at h
  exact h.not_ge (min_le_right _ _)

lemma ticket_fixed {u : ℝ} (x : W A 1) (hu : K ≤ u) (hv : u ≤ K+D.high) :
    D.rebate ≤ D.ticket K u (D.ell x) := by
  have he : D.ell x ≤ D.high := by simpa using D.le_high x
  have hl : D.low ≤ D.ell x := by simpa using D.low_le x
  rw [ticket,D.ramp_mid (hu.trans (le_add_of_nonneg_right (D.ell_nn x)))
    (by linarith),D.ramp_mid hu (by linarith [D.high_pos]),←sub_div]
  exact div_le_div_of_nonneg_right (by linarith) (by linarith [D.high_pos])

end SIFS

end SimilarityDimension
