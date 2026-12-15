import SimilarityDimension.Recognition
import SimilarityDimension.Effective

/-! Polynomial sparsity and finite information control the full moving-sector charge. -/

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
variable {s g M q d₀ p : ℕ} {t τ a : ℝ} (P : (atlas L h).Route s p)

abbrev breadth (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Atlas.Route.width (Entries E) (Axes E)

def Price (C : Calibration τ M) := (C.band 0 0).priceFactor
def Run (C : Calibration τ M) (a : ℝ) (b : ℕ) := (C.band 0 0).runningFactor a b

lemma price_nn (C : Calibration τ M) : 0 ≤ Price C :=
  (factors (C.band 0 0) le_rfl 1).1

lemma run_nn (C : Calibration τ M) (ha : 1 ≤ a) (i : ℕ) : 0 ≤ Run C a i :=
  (factors (C.band 0 0) ha i).2

lemma tiny_fee (C : Calibration τ M) (T : ℕ)
    (hb : (P.stages T).card ≤ q*(n+3)^d₀) :
    (P.stages T).card * (C.band d₀ n).tiny (breadth E) ≤ q*(2*(breadth E:ℝ)) := by
  have hh : 0 ≤ (C.band d₀ n).tiny (breadth E) := by
    rw [Band.tiny]
    have hp := (C.band d₀ n).base
    positivity
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hb) hh).trans ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,mul_assoc]
  exact mul_le_mul_of_nonneg_left (C.tiny _) (Nat.cast_nonneg _)

theorem metered (C : Calibration τ M) (T : ℕ)
    (hb : (P.stages T).card ≤ q*(n+3)^d₀)
    (hr : D.Runs V n s g T m t τ M (C.reach d₀))
    (ha : 1 ≤ a) (hu : breadth E * Real.exp (-a/2) ≤ τ)
    {r v : ℝ} (hc : ∀ N : ℕ, (∑ j ∈ range N, P.receipt j) ≤ r)
    (hf : ∀ N : ℕ, (∑ j ∈ range N, P.fixedCost j) ≤ v) :
    (∑ j ∈ range T, P.movingCost j) ≤ Price C * D.budget n g +
      Run C a (breadth E) * (r+v) + q*(2*(breadth E:ℝ)) + 2*r := by
  have hh := P.moving_total (D.source g m) (D.source_pos g m) (D.lens t) (C.band d₀ n)
    rfl T (calibrated L h P C hr) ha hu hc hf
  exact hh.trans (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (gain L h s g hr.1 hr.2.1) (price_nn C)) le_rfl)
    (tiny_fee L h P C T hb)) le_rfl)


end SIFS

end SimilarityDimension
