import OscillatingBox.Digits
import OscillatingBox.Parameter

/-! One grid at the peak frequency, with error bounded by the whole target scale. -/
noncomputable section
namespace OscillatingBox
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

lemma digit_code {r p B i j : ℕ} (hp : p ≤ 2^r) (hi : i < 2^B) (hj : j < 2^B) :
    2^r * i + p*j < 2^(B+r+1) := by
  have h1 := Nat.mul_lt_mul_of_pos_left hi (Nat.two_pow_pos r)
  have h2 := (Nat.mul_le_mul_right j hp).trans_lt
    (Nat.mul_lt_mul_of_pos_left hj (Nat.two_pow_pos _))
  rw [pow_succ,pow_add,mul_comm (2^B)]
  omega

lemma shift_code {t : ℝ} {r p B i j : ℕ} (ht : Near t r p)
    (hi : i < 2^B) (hj : j < 2^B) :
    ∃ k : Fin (2^(B+r+1)), ∃ e ∈ Set.Icc (0:ℝ) (s (r^2)),
      shift t B i j = k.val * s (B+r) + e := by
  let e := (t-p*s r) * ((j:ℝ)*s B)
  have he : 0 ≤ (j:ℝ) * s B := mul_nonneg (Nat.cast_nonneg _) (s_nonneg _)
  have he' : (j:ℝ) * s B ≤ 1 :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj.le) (s_nonneg _)).trans_eq (nat_mul_s B)
  refine ⟨⟨_,digit_code ht.bounded hi hj⟩,e,⟨mul_nonneg (sub_nonneg.mpr ht.below) he,?_⟩,?_⟩
  · exact (mul_le_of_le_one_right (sub_nonneg.mpr ht.below) he').trans (by linarith [ht.above])
  · simp only [shift,e,s_add]
    push_cast
    linear_combination -(i:ℝ) * s B * mul_s r

end OscillatingBox
