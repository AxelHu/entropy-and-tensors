import SimilarityDimension.Voucher

/-! From the matching theorem to simultaneous square-root moment control for arbitrary successive histories. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

open Real

def Wallet (B : ℝ) (w : ℕ → W A n → ℝ) :=
  (∀ j x, 0 ≤ w j x) ∧
  ∀ (j : ℕ) (x y : W A n), (D.law n).p x = (D.law n).p y → D.L x = D.L y →
    4^j*D.Gap x y ≤ B → √(4^j*D.Gap x y) ≤ w j x + w j y

theorem wallets (hs : D.Strict) {b : ℕ} {δ B ε : ℝ} (hd : 0 < δ) (h : D.Spans b δ)
    (hB : 0 < B) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∃ w : ℕ → W A n → ℝ, D.Wallet B w ∧
      ∀ T : ℕ, (∑ j ∈ range T, mean (D.law n) (w j)) ≤ C + n*ε := by
  let e := ε / (2*√B)
  have hem : 2*√B*e = ε := mul_div_cancel₀ _ (by positivity)
  let c := δ * (B/16)
  have hc : 0 < c := by unfold c; positivity
  let u := B*(1+D.radius)
  obtain ⟨J,hJ⟩ := D.dispersion hs b hc u (show 0 < e by unfold e; positivity)
  refine ⟨2*√B*J,by positivity,fun n hn => ?_⟩
  let f (k : ℕ) := Moves (D.sensor n b (age k) c u hc)
  obtain ⟨S,hS⟩ := enough_shells (D.Gap (n:=n)) B
  refine ⟨voucher S f B,⟨voucher_nn _ _ _,fun j x y hp hl hh => ?_⟩,fun T => ?_⟩
  · have hxy : 0 ≤ D.Gap x y := norm_nonneg _
    rcases hxy.eq_or_lt with h0|h0
    · rw [←h0,mul_zero,sqrt_zero]
      exact add_nonneg (voucher_nn _ _ _ _ _) (voucher_nn _ _ _ _ _)
    obtain ⟨k,hjk,hk,ha,hu⟩ := find_age h0 hh
    have hit := (D.sensor_spec n b (age k) c u hc).2 x y
      (D.encounter_gap h hd hp hl ha hu)
    rcases hit with hx|hy
    · exact (voucher_hit hxy hk (hS x y h0 k hk) hjk (f:=f) hx).trans
        (le_add_of_nonneg_right (voucher_nn _ _ _ _ _))
    · exact (voucher_hit hxy hk (hS x y h0 k hk) hjk (f:=f) hy).trans
        (le_add_of_nonneg_left (voucher_nn _ _ _ _ _))
  · have hz := hJ n hn (S.image age)
    rw [sum_image age_strict.injective.injOn] at hz
    refine (voucher_sum S f B (D.law n) T).trans ?_
    refine (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 2*√B)).trans_eq ?_
    linarith [congrArg (fun r : ℝ => n*r) hem]

end SIFS

end SimilarityDimension
