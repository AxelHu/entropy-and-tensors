import SimilaritySlices.Hits
import SimilarityDimension.Dimensions

/-! Thinned measures at every block depth with a common inverse-linear loss bound. -/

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

open Metric MeasureTheory Filter Topology
variable [MeasurableSpace E] [BorelSpace E]

open Real
open Submodule
variable (V : Submodule ℝ E) (h : D.Stable V)

lemma lost_univ_keys {Ω : Type*} [Fintype Ω] (κ : Law Ω) : lost κ univ = 0 := by
  rw [lost,compl_univ]; simp [mass]

theorem sliced_packets {X : Set E} (hc : IsCompact X) (he : ∀ᵐ x ∂D.measure, x ∈ X)
    (m : ℕ) :
    ∃ (C : ℝ) (ν : ℕ → Measure E), 0 ≤ C ∧ (∀ n, ν n ≤ D.measure) ∧
      (∀ n, (D.measure - ν n) Set.univ ≤ ENNReal.ofReal (C/n)) ∧
      ∀ n : ℕ, 0 < n → ∀ x z : E, x ∈ ball z (exp (-(n*(m*D.chi-1)))) →
        ∀ S : Set Vᗮ, MeasurableSet S →
        ν n (ball z (exp (-(n*(m*D.chi-1)))) ∩ out V ⁻¹' S) ≤
        ENNReal.ofReal (D.measure.real (ball x ((diam X + 2) * exp (-(n*(m*D.chi-1))))) *
          exp (n*((D.down V h).exactH m+1))) * D.measure (out V ⁻¹' S) := by
  let Q := D.down V h
  obtain ⟨C,hC⟩ := heavy_keys (D.law m) (words_pos D.μ D.pos) Q.F D.ell
  rw [D.ell_mean] at hC
  let L := max C 0
  have hk (n : ℕ) : ∃ U : Finset (W (W A m) n),
      lost (words (D.law m) n) U ≤ L/n ∧ (0 < n →
      (∀ w ∈ U, n*(m*D.chi-1) ≤ D.dur w) ∧
      (∀ w ∈ U, exp (-(n*(Q.exactH m+1))) ≤
        prob (words (D.law m) n) (seriesKey Q.F) (seriesKey Q.F w))) := by
    rcases n.eq_zero_or_pos with rfl|hn
    · exact ⟨univ,by rw [lost_univ_keys]; positivity,by simp⟩
    obtain ⟨U,hu,ht,hl⟩ := hC n hn
    exact ⟨U,hu.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)),
      fun _ => ⟨ht,hl⟩⟩
  choose U hu he' using hk
  let ν (n : ℕ) := eraseLaw D.measure (words (D.law m) n) (roll D.F) (U n)
  refine ⟨L,ν,le_max_right _ _, fun n =>
    (D.block_balance m n).erase_le (roll_meas D.F_meas) (U n),fun n => ?_,?_⟩
  · exact ((D.block_balance m n).erase_loss (roll_meas D.F_meas) (U n)).trans
      (ENNReal.ofReal_le_ofReal (hu n))
  · intro n hn x z hx S hs
    exact D.joint_ball V h hc he (he' n hn).1 (he' n hn).2 hx S hs


end SIFS

end SimilarityDimension
