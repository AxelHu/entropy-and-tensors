import DiagonalDimension.ScalePath

/-! A common terminal horizon for every future sequence of scales. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {I Ω K : Type*} [Fintype I] [Fintype Ω]

open Filter Topology

lemma horizon {M : ℕ} (Y : Ω → I → ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ P : ScalePath I M, (P.ladder Y ε).Ends Y n := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ x y : Ω, ∀ i : I, Y x i ≠ Y y i →
      1 < 2^n * |Y x i / ε - Y y i / ε| := by
    rw [eventually_all]
    intro x
    rw [eventually_all]
    intro y
    rw [eventually_all]
    intro i
    by_cases h : Y x i = Y y i
    · exact Eventually.of_forall fun _ h' => (h' h).elim
    have hp : 0 < |Y x i / ε - Y y i / ε| := by
      rw [←sub_div]
      exact abs_pos.mpr (div_ne_zero (sub_ne_zero.mpr h) he.ne')
    have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
    exact (ht.eventually (eventually_gt_atTop (1 / |Y x i / ε - Y y i / ε|))).mono
      fun n hn _ => (div_lt_iff₀ hp).mp hn
  filter_upwards [h] with n hn
  intro P x y hh
  funext i
  by_contra hne
  have h' := ((P.ladder Y ε).axis i).grows 0 n x y
  simp only [Ladder.axis,ScalePath.ladder,zoom,P.start,div_one,zero_add] at h'
  exact (hn x y i hne).not_ge (h'.trans (hh i))

def sumEntropy (μ : Law Ω) (Y : Ω → I → ℝ) (m : ℕ) :=
  (words μ m).H (familySum (Fin m) Y)

theorem window_lower (μ : Law Ω) (Y : Ω → I → ℝ) {M : ℕ} (m a : ℕ)
    (ε : ℝ) (P : ScalePath I M) (n : ℕ) (he : (P.ladder Y ε).Ends Y n) :
    (m:ℝ) * μ.H Y ≤ (m:ℝ) * μ.H (tags (fun x i => Y x i / ε)) +
      sumEntropy μ Y m + unitCost m M *
        ((Fintype.card I:ℝ) * (AffineOverlap.budget a * AffineOverlap.rate μ) +
          2^a * ∑ j ∈ range n, peak μ (zoom ε (P.r j) Y)) := by
  rw [←P.start_tags]
  exact (P.ladder Y ε).lower μ Y M m n a (P.ladder_steps Y ε) (P.ladder_reads Y ε m) he

end DiagonalDimension
