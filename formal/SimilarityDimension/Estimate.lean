import SimilarityDimension.ThinWallet
import SimilarityDimension.Allowance

/-! A single finite inequality for the gap of exact map entropy over the natural reading. -/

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

variable (V : Submodule ℝ E) {k : ℕ} {c d : ℝ} {b f : ℕ}

variable {D V} (L : D.Record V n k c b) {w : ℕ → W A n → ℝ}
    (h : D.Wallet (factor E) w)

open SimilarityOverlap Atlas.Route
variable {s g M q d₀ : ℕ} {t τ a : ℝ} (P : (atlas L h).Route s k)

variable {ε : ℝ}

def Record.Cheap (L : D.Record V n k c b) (ε : ℝ) :=
  ∀ v, (words (post (D.law n) L.label v) k).H (familySum (Fin k) (D.still V)) ≤
    k * (n*ε)

theorem fixed_small (hk : 0 < k) (he : 0 < ε) (hc : L.Cheap ε) (hf : D.Frugal k n w ε)
    (T : ℕ) : (∑ j ∈ range T, P.fixedCost j) ≤ 2*(n*ε) := by
  have hh := ((le_add_of_nonneg_right (sideBank_nn (atlas L h).μ (atlas L h).r
    (atlas L h).Y k (P.k T))).trans (P.fixed_price T)).trans
    (add_le_add (sideBank_cap _ _ _ _ _ hc) (frugal_cut L h P hf T).2)
  have hp : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hk : (0:ℝ) < k)
  linarith only [hh,le_mul_of_one_le_left (show 0 ≤ (n:ℝ)*ε by positivity) hp]

def Meter (C : Calibration τ M) (a : ℝ) (i : ℕ) := 5 + Price C + 3*Run C a i

lemma meter_pos (C : Calibration τ M) (ha : 1 ≤ a) (i : ℕ) : 0 < Meter C a i := by
  unfold Meter
  linarith [price_nn C,run_nn C ha i]

theorem estimate (C : Calibration τ M) (ha : 1 ≤ a) (hu : breadth E * Real.exp (-a/2) ≤ τ)
    (hk : 0 < k) (he : 0 < ε) (hc : L.Cheap ε) (hf : D.Frugal k n w ε)
    (hstart : D.toll+q*(2*(breadth E:ℝ))+baseFee E s ≤ n*ε)
    (hbudget : D.budget n g ≤ n*ε)
    (hcard : ∀ T : ℕ, (P.stages T).card ≤ q*(n+3)^d₀)
    (hr : ∀ T : ℕ, ∃ (m : ℕ) (t : ℝ), D.Runs V n s g T m t τ M (C.reach d₀)) :
    D.exactH n ≤ c+n*D.s + n*ε*Meter C a (breadth E) := by
  obtain ⟨T,hT⟩ := terminal L h P
  obtain ⟨m,t,ht⟩ := hr T
  have hfix := fixed_small L h P hk he hc hf
  have hp := metered L h P C T (hcard T) ht ha hu (fun j => (frugal_cut L h P hf j).1) hfix
  refine (hT.trans_eq (P.total T)).trans
    ((add_le_add (add_le_add (start_price L h s) (hfix T)) hp).trans ?_)
  unfold Meter
  linarith only [D.reading_upper n,hstart,mul_le_mul_of_nonneg_left hbudget (price_nn C)]


end SIFS

end SimilarityDimension
