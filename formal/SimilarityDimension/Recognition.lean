import SimilarityDimension.Campaign
import SimilarityDimension.UpperCut

/-! A finite observation common to every look-ahead in the prescribed range. -/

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

open SimilarityOverlap
variable (V : Submodule ℝ E) {g j l : ℕ} {t τ : ℝ}

def Runs (n s g T m : ℕ) (t τ : ℝ) (M : ℕ) (K : ℝ) :=
  (n*D.high ≤ t) ∧ (t ≤ m*D.low) ∧
  ∀ j, s ≤ j → j < s+T → ∀ l, M ≤ l → Even l →
    (l:ℝ) ≤ K*(1+log ((n:ℝ)+3)) → D.Detects V g m n j l t τ

def Recognizes :=
  ∃ τ : ℝ, 0 < τ ∧ ∃ M : ℕ, ∀ K ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    ∃ s g : ℕ, (s:ℝ) ≤ n*ε ∧ (g:ℝ) ≤ n*ε ∧ ∀ T : ℕ, ∃ (m : ℕ) (t : ℝ),
      D.Runs V n s g T m t τ M K

variable {D V} {k : ℕ} {c : ℝ} {b : ℕ}
variable (L : D.Record V n k c b) {w : ℕ → W A n → ℝ}
    (h : D.Wallet (factor E) w)

open SimilarityOverlap
variable {s p : ℕ} (P : (atlas L h).Route s p)

theorem calibrated {M d T : ℕ} (C : Calibration τ M)
    (hr : D.Runs V n s g T m t τ M (C.reach d)) :
    (C.band d n).Provides (P.tree (D.source g m) (D.source_pos g m)) (P.stages T)
        (P.close τ) (D.lens t) := by
  intro i hi x hk
  obtain ⟨j,hj,_,rfl⟩ := P.positions hi
  obtain ⟨hl,he,hu⟩ := C.pass hk
  exact Tree.tests_of_lists _ (campaign L h P he (hr.2.2 (s+j) (by omega) (by omega) _ hl he hu) x)

end SIFS

end SimilarityDimension
