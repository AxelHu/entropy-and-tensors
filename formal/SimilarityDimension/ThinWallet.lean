import SimilarityDimension.Metered
import DiagonalDimension.SmallTerms

/-! Both charges are uniformly sublinear for fixed replication multiplicity. -/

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

open Filter Topology
def Frugal (k n : ℕ) (w : ℕ → W A n → ℝ) (ε : ℝ) :=
  ∀ T : ℕ, (∑ j ∈ range T, mean (D.law n) (w j)) ≤
    n*ε/(1+cutPrice (Entries E)+fixedPrice (Axes E) k)

lemma frugal (hs : D.Strict) {b : ℕ} {δ ε : ℝ} (hd : 0 < δ) (h : D.Spans b δ)
    (k : ℕ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ w : ℕ → W A n → ℝ,
      D.Wallet (factor E) w ∧ D.Frugal k n w ε := by
  let C := 1+cutPrice (Entries E)+fixedPrice (Axes E) k
  have hc : 0 < C := by
    have := fixedPrice_nn (I:=Axes E) k
    unfold C cutPrice
    positivity
  have hb : 0 < factor E := by unfold factor;positivity
  have hp : 0 < ε/C/2 := by positivity
  obtain ⟨c,_,hw⟩ := D.wallets hs hd h hb hp
  filter_upwards [small_fixed c hp,eventually_gt_atTop (0:ℕ)] with n hn hn'
  obtain ⟨w,hw,hf⟩ := hw n hn'
  refine ⟨w,hw,fun T => (hf T).trans ?_⟩
  change _ ≤ n*ε/C
  rw [mul_div_assoc]
  linarith


variable (V : Submodule ℝ E) {k : ℕ} {c d : ℝ} {b f : ℕ}

variable {D V} (L : D.Record V n k c b) {w : ℕ → W A n → ℝ}
    (h : D.Wallet (factor E) w)

open Atlas.Route
variable {ε : ℝ} {s : ℕ} (P : (atlas L h).Route s k)

theorem frugal_cut (hf : D.Frugal k n w ε) (T : ℕ) :
    (∑ j ∈ range T, P.receipt j) ≤ n*ε ∧
    fixedPrice (Axes E) k * (∑ j ∈ range T, mean (D.law n) (w (s+j))) ≤ n*ε := by
  let r := ∑ j ∈ range T, mean (D.law n) (w (s+j))
  have hr : 0 ≤ r := sum_nonneg fun j _ => mean_nn _ (h.1 _)
  have hu : r ≤ n*ε/(1+cutPrice (Entries E)+fixedPrice (Axes E) k) :=
    wage (D:=atlas L h) hf
  have h₁ : 0 ≤ cutPrice (Entries E) := by unfold cutPrice; positivity
  have h₂ : 0 ≤ fixedPrice (Axes E) k := fixedPrice_nn _
  rw [le_div_iff₀ (by positivity)] at hu
  refine ⟨(P.moving_price T).trans ?_,?_⟩
  · change cutPrice (Entries E)*r ≤ _
    nlinarith
  · change _ * r ≤ _
    nlinarith


end SIFS

end SimilarityDimension
