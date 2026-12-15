import SimilarityOverlap.Charge

/-! Pruning of small charges and of the extremely rare answer probabilities. -/
noncomputable section
namespace SimilarityOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

/-- One answer of surprise J nats calls for a k = ceil (J / δ) test
of length a k steps, if k is in the band [lo, hi]. -/
structure Band where
  a : ℕ
  lo : ℕ
  hi : ℕ
  δ : ℝ
  u : ℝ
  t : ℝ
  base : 0 < δ
  price : 0 < u
  floor : 2 ≤ lo
  order : lo ≤ hi
  far : 1 ≤ δ * hi
  gap : u ≤ t
  below : 4 * u * a ≤ δ
  above : δ ≤ t * a
  long : 32 ≤ u * (a * lo : ℕ)
  decay : Real.exp (-((a * lo - 1 : ℕ) : ℝ) * t) ≤ (1 - Real.exp (-t))/16

namespace Band
variable (B : Band)

def idx (J : ℝ) : ℕ := ⌈J / B.δ⌉₊
def levels := Icc B.lo B.hi

lemma t_pos : 0 < B.t := B.price.trans_le B.gap
lemma a_pos : 0 < B.a := by
  have h := B.above
  by_contra! h0
  rw [show B.a = 0 by omega,Nat.cast_zero,mul_zero] at h
  exact B.base.not_ge h

lemma low (J : ℝ) : J ≤ B.δ * B.idx J := by
  rw [mul_comm,←div_le_iff₀ B.base]
  exact Nat.le_ceil _

lemma high {J : ℝ} (hJ : 0 ≤ J) : B.δ * B.idx J < J + B.δ := by
  have h := Nat.ceil_lt_add_one (div_nonneg hJ B.base.le)
  have hh := mul_lt_mul_of_pos_left h B.base
  rwa [mul_add,mul_div_cancel₀ _ B.base.ne',mul_one] at hh

lemma valid_small {J : ℝ} (hJ : 0 ≤ J) (h : B.idx J ∈ B.levels) :
    2*B.u*(B.a * B.idx J : ℕ) ≤ J := by
  have h2 : (2:ℝ) ≤ B.idx J := by exact_mod_cast B.floor.trans (mem_Icc.mp h).1
  have h' := mul_le_mul_of_nonneg_right B.below (Nat.cast_nonneg (α := ℝ) (B.idx J))
  rw [Nat.cast_mul]
  linarith [B.high hJ, mul_le_mul_of_nonneg_left h2 B.base.le]

lemma valid_big (J : ℝ) : J ≤ B.t * (B.a * B.idx J : ℕ) := by
  rw [Nat.cast_mul,←mul_assoc]
  exact (B.low J).trans (mul_le_mul_of_nonneg_right B.above (Nat.cast_nonneg _))

end Band

namespace Tree
variable {Ω K : Type*} [Fintype Ω] (T : Tree Ω K)

lemma cheap {C : ℝ} {i : ℕ} {x : Ω} (h : T.J i x ≤ C) :
    T.J i x ≤ Real.exp C * T.cost i x := by
  have hw := Real.exp_le_exp.mpr h
  rw [J,Real.exp_neg,Real.exp_log (T.q_pos i x)] at hw
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw (T.cost_nn i x))
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr (T.q_pos i x))
  rw [Real.log_inv] at hh
  rw [J,cost,mul_sub,mul_one,inv_mul_cancel₀ (T.q_pos _ _).ne']
  exact hh

lemma pricey {C : ℝ} (hc : 1 ≤ C) {i : ℕ} {x : Ω} (h : C ≤ T.J i x) :
    T.J i x ≤ C * Real.exp (-C) * (T.q i x)⁻¹ := by
  have he : (T.q i x)⁻¹ = Real.exp (T.J i x) := by
    rw [J,Real.exp_neg,Real.exp_log (T.q_pos i x)]
  rw [he,mul_assoc,←Real.exp_add]
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-C + T.J i x))
      (show 0 ≤ C by linarith)
  nlinarith

lemma reciprocal_mean (i : ℕ) : mean T.μ (fun y => (T.q i y)⁻¹) ≤ T.b := by
  rw [←T.tot i]
  exact (mean_mono _ (T.reciprocal i)).trans_eq (mean_const _ _)

end Tree

end SimilarityOverlap
