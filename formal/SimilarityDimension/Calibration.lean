import SimilarityOverlap.FiniteCharge

/-! A single price, even step size and lower cutoff work for every finite problem. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open SimilarityOverlap Real

variable {τ : ℝ} {a r n d M : ℕ}


structure Calibration (τ : ℝ) (M : ℕ) where
  a : ℕ
  r : ℕ
  u : ℝ
  price : 0 < u
  floor : 2 ≤ r
  large : M ≤ a*r
  even : Even a
  gap : u ≤ τ
  below : 4 * u * a ≤ 1
  above : 1 ≤ τ * a
  long : 32 ≤ u * (a * r : ℕ)
  decay : exp (-((a * r - 1 : ℕ) : ℝ) * τ) ≤ (1 - exp (-τ))/16

theorem calibrate (hτ : 0 < τ) (M : ℕ) : Nonempty (Calibration τ M) := by
  obtain ⟨b,hb⟩ := exists_nat_ge (1/τ)
  let a := 2*b
  have hu : 1 ≤ τ*a := by
    rw [div_le_iff₀ hτ] at hb
    exact (hb.trans_eq (mul_comm _ _)).trans
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show b ≤ a by unfold a; omega)) hτ.le)
  have ha : 0 < a := by
    have : 0 < (a:ℝ) := pos_of_mul_pos_right (zero_lt_one.trans_le hu) hτ.le
    exact Nat.cast_pos.mp this
  let u := (4*(a:ℝ))⁻¹
  have hp : 0 < u := by unfold u; positivity
  have he : 4*u*a = 1 := by
    rw [mul_comm 4,mul_assoc]
    exact inv_mul_cancel₀ (by positivity)
  let v := (1-exp (-τ))/16
  have hv : 0 < v := div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (by linarith))) (by norm_num)
  obtain ⟨q,hq⟩ := exists_nat_ge (-log v/τ)
  let r := M+q+130
  have hr : r ≤ a*r := Nat.le_mul_of_pos_left _ ha
  refine ⟨⟨a,r,u,hp,by unfold r;omega,by unfold r at *;omega,even_two_mul b,?_,he.le,hu,?_,?_⟩⟩
  · apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr ha : (0:ℝ) < a)
    linarith
  · rw [Nat.cast_mul]
    have hr' : (128:ℝ) ≤ r := by exact_mod_cast (show 128 ≤ r by unfold r; omega)
    linarith [congrArg (fun z : ℝ => z*r) he]
  · have h' : (q:ℝ) ≤ (↑(a*r-1):ℝ) := Nat.cast_le.mpr (by unfold r at *;omega)
    rw [div_le_iff₀ hτ] at hq
    exact (exp_le_exp.mpr (show _ ≤ log v by linarith [mul_le_mul_of_nonneg_right h' hτ.le])).trans
      (exp_log hv).le

end SimilarityDimension
