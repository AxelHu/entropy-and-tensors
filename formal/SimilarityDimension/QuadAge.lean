import SimilarityDimension.Probes

/-! Quaternary scales in the natural logarithmic clock. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real


def age (k : ℕ) := ⌊(k:ℝ)*log 4⌋₊

lemma log4ge : 1 ≤ log 4 := by
  have h := log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [log_inv] at h
  rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
  norm_num at *
  linarith

lemma log4pos : 0 < log 4 := zero_lt_one.trans_le log4ge

lemma age_strict : StrictMono age := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rw [Nat.lt_iff_add_one_le]
  unfold age
  rw [←Nat.floor_add_natCast (mul_nonneg (Nat.cast_nonneg _) log4pos.le)]
  refine Nat.floor_mono ?_
  push_cast
  linarith [log4ge]

lemma four_exp (n : ℕ) : exp (n*log 4) = 4^n := by
  rw [exp_nat_mul,exp_log (by norm_num)]

lemma age_le (k : ℕ) : exp (age k) ≤ 4^k := by
  rw [←four_exp,exp_le_exp]
  exact Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) log4pos.le)

lemma le_age (k : ℕ) : (4:ℝ)^k ≤ exp (age k)*4 := by
  have h := (Nat.lt_floor_add_one ((k:ℝ)*log 4)).le.trans
    (add_le_add_right log4ge _)
  rw [←four_exp]
  simpa only [exp_add,exp_log (show (0:ℝ) < 4 by norm_num)] using exp_le_exp.mpr h

lemma find_age {B d : ℝ} {j : ℕ} (hd : 0 < d) (h : 4^j*d ≤ B) :
    ∃ k : ℕ, j ≤ k ∧ 4^k*d ≤ B ∧ B/16 ≤ exp (age k)*d ∧ exp (age k)*d ≤ B := by
  rw [←le_div_iff₀ hd] at h
  obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near
    ((one_le_pow₀ (show (1:ℝ) ≤ 4 by norm_num)).trans h) (show (1:ℝ) < 4 by norm_num)
  have hj : j < k+1 := lt_of_not_ge (fun e => (h.trans_lt hk').not_ge
    (pow_le_pow_right₀ (by norm_num) e))
  rw [le_div_iff₀ hd] at hk
  rw [div_lt_iff₀ hd,pow_succ] at hk'
  refine ⟨k,by omega,hk,?_,(mul_le_mul_of_nonneg_right (age_le k) hd.le).trans hk⟩
  linarith [mul_le_mul_of_nonneg_right (le_age k) hd.le]

lemma decay_card (k T : ℕ) :
    (∑ j ∈ range T, if j ≤ k then ((2:ℝ)^j / 2^k) else 0) ≤ 2 := by
  rw [←sum_filter]
  refine (sum_le_sum_of_subset_of_nonneg (t:=range (k+1)) (fun _ h =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp h).2)) (fun _ _ _ => by positivity)).trans ?_
  rw [←sum_div,div_le_iff₀ (by positivity)]
  have h := geom_sum_mul (2:ℝ) (k+1)
  rw [pow_succ] at h
  linarith

end SimilarityDimension
