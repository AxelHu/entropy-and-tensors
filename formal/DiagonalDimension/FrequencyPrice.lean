import DiagonalDimension.Testing

/-! Every nonzero frequency sees a definite fraction of the corresponding moment. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {I Ω Γ K : Type*} [Fintype I] [Fintype Ω] [Fintype Γ]

def dims (μ : Law Ω) (X : Ω → I → ℝ) (s : I → ℝ) (i : I) := width (axisV μ X i) (s i)

omit [Fintype I] in
lemma dims_pos (μ : Law Ω) (X : Ω → I → ℝ) (s : I → ℝ) (i : I) : 0 < dims μ X s i :=
  width_pos _ _

lemma freq_price {K V d s : ℝ} (hk : 0 < K) (hv : 0 ≤ V) (hs : s ≠ 0)
    (hd : d ≠ 0 → 1 < width V s) :
    d^2 ≤ (4*K^2) * ((d / (K*width V s*s))^2 * V) := by
  by_cases he : d = 0
  · simp [he]
  have hp := aperture_hi hs (hd he)
  have hu := pow_le_pow_left₀ (aperture_pos V hs).le hp 2
  rw [aperture,mul_pow,mul_pow,sq_abs,Real.sq_sqrt hv] at hu
  have hw : (0:ℝ) < width V s := Nat.cast_pos.mpr (width_pos _ _)
  rw [div_pow,div_mul_eq_mul_div,←mul_div_assoc,le_div_iff₀ (sq_pos_of_ne_zero (by positivity))]
  linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg (d*K))]

namespace DIFS
variable {A : Type*} [Fintype A] (D : DIFS A I)
variable (B : Finset (List A)) (ν : Law Γ) (Z : Γ → I → ℝ)

def exponent (I : Type*) [Fintype I] (c : ℝ) := (1/8) / (4*Dsize I^2*c)

lemma exponent_pos {c : ℝ} (hc : 0 < c) : 0 < exponent I c := by
  have := Dsize_pos I
  unfold exponent
  positivity

lemma price_delta (s : I → ℝ) (hs : ∀ i, s i ≠ 0) {c : ℝ} (hc : 0 < c) (hf : D.Spans B c)
    (m n : Freq (dims ν Z s)) :
    exponent I c * (∑ i, delta (dims ν Z s) m n i ^ 2) ≤
      (1/8) * ∑ w : B, spread ν (D.projects B Z (dims ν Z s) s (delta (dims ν Z s) m n) w) := by
  let q := dims ν Z s
  let d := delta q m n
  have hu (i : I) : d i ≠ 0 → 1 < q i := by
    intro h
    by_contra! he
    have ha := (m i).isLt
    have hb := (n i).isLt
    change (m i).val < q i at ha
    change (n i).val < q i at hb
    exact h (by unfold d delta;rw [show (m i).val = 0 by omega, show (n i).val = 0 by omega];simp)
  have h := sum_le_sum (s:=univ) (fun i _ =>
    freq_price (Dsize_pos I) (axisV_nn ν Z i) (hs i) (hu i))
  rw [←mul_sum] at h
  have hp := Dsize_pos I
  have hh := h.trans (mul_le_mul_of_nonneg_left (D.test_energy B ν Z q s d hf) (by positivity))
  unfold exponent
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  unfold q d at *
  linarith
end DIFS

end DiagonalDimension
