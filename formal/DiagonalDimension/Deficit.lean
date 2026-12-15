import DiagonalDimension.Mild
import DiagonalDimension.UpperAxis

/-! Matching the small-ball lower bound to the marginal code lengths. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I]

variable (B : Finset (List A)) {Γ : Type*} [Fintype Γ] (ν : Law Γ) (Z : Γ → I → ℝ)

def entropyCost (c : ℝ) := Real.log (4 * (2 * geom (exponent I c)) ^ Fintype.card I) +
  (Fintype.card I:ℝ)*penalty (D.frameCost B)

lemma frame_deficit (s : I → ℝ) (hs : ∀ i, s i ≠ 0) {c : ℝ} (hc : 0 < c) (hf : D.Spans B c)
    (hm : D.Mild B ν Z s) {v : ℝ} (hv : 0 < v) (j : I) (hj : v ≤ axisV ν Z j)
    (T : Finset I) (ht : j ∉ T) :
    Real.log (Real.sqrt v) - Real.log |s j| - D.entropyCost B c ≤
    deficit (iid B ν) (keep T) (atScale s (D.combine B Z)) := by
  have hl := kernel_entropy _ _ _ (dims_pos ν Z s) (exponent_pos hc)
    (D.decay B ν Z s hs hc hf hm)
  have hu := axis_upper (iid B ν) (D.combine B Z) s hs (D.frameCost_nn B)
    (axisV_nn ν Z) (D.combine_cap B ν Z) j T ht
  have hw := width_log (hs j) hv hj
  unfold deficit entropyCost
  unfold dims at hl
  change _ ≤ _ - (iid B ν).H (fun x => keep T (grid s (D.combine B Z x)))
  linarith

theorem gain_lower (n : ℕ) {c : ℝ} (hc : 0 < c) (hf : D.Spans B c)
    (hm : ∀ x : W A n, D.Mild B ν Z (D.L x)) {v : ℝ} (hv : 0 < v)
    (j : I) (hj : v ≤ axisV ν Z j) (S : Finset I) :
    D.F (S.erase j) n + (n:ℝ) * D.chi j - D.F S n ≤
      D.tariff B * D.budget S ν Z (depth B) n +
      (D.entropyCost B c + fee I 2 + fee I (Fintype.card B+1) - Real.log (Real.sqrt v)) := by
  have h := (mean_mono (D.law n) fun x =>
    D.frame_deficit B ν Z (D.L x) (D.Lne x) hc hf (hm x) hv j hj
      (S.erase j) (notMem_erase j S)).trans
    (D.frame_pressure B S ν Z n (S.erase j) (erase_subset _ _))
  rw [mean_sub,mean_sub,mean_const,mean_const] at h
  have he := D.L_mean n j
  rw [mean_neg] at he
  linarith

end DIFS

end DiagonalDimension
