import SimilarityDimension.LightTiles
import SimilarityDimension.LowerLocal
import SimilarityDimension.EntropyMinimum

/-! At a fixed quotient, the rank plus the exact-map entropy rate gives the upper local exponent. -/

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

omit [MeasurableSpace E] [BorelSpace E] in
lemma upper_block {b : ℝ} (hb : finrank ℝ V + (D.down V h).rate / D.chi < b) :
    ∃ m : ℕ, 0 < (m:ℝ)*D.chi-1 ∧
      (D.down V h).exactH m + 1 < (b-finrank ℝ V)*(m*D.chi-1) := by
  let Q := D.down V h
  let v := b-finrank ℝ V
  have hh : Q.rate < v*D.chi := (div_lt_iff₀ D.chi_pos).mp (by unfold v; linarith)
  obtain ⟨w,hw,hw'⟩ := exists_between hh
  obtain ⟨m,hm,hp,hi,he⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((small_fixed 1 D.chi_pos).and ((small_fixed (1+v) (sub_pos.mpr hw')).and
      (Q.exact_limit.eventually (gt_mem_nhds hw))))).exists
  refine ⟨m,by linarith only [hp],?_⟩
  change Q.exactH m + 1 < v * _
  have ht : Q.exactH m < w*m := (div_lt_iff₀ (Nat.cast_pos.mpr hm)).mp he
  linarith only [ht,hi]

theorem upper_square {b : ℝ} (hb : finrank ℝ V + (D.down V h).rate / D.chi < b) :
    ∃ d : ℝ, 0 < d ∧ ∀ᵐ z ∂D.measure, ∀ᶠ n : ℕ in atTop,
      exp (-(n^2*(b*d))) ≤ D.measure.real (ball z (D.stretch V*exp (-(n^2*d)))) := by
  obtain ⟨m,hd,he⟩ := D.upper_block V h hb
  let d := m*D.chi-1
  let Q := D.down V h
  let a := Q.exactH m + 1
  let δ := a + finrank ℝ V * d - b*d
  have hδ : δ < 0 := by
    unfold δ a d Q
    linarith only [he]
  let S (n : ℕ) := {z | D.measure.real (ball z (D.stretch V*exp (-(n*d)))) < exp (-(n*(b*d)))}
  obtain ⟨C,hC⟩ := word_list (D.law m) (words_pos D.μ D.pos) Q.F D.ell
  rw [D.ell_mean] at hC
  have hh (n : ℕ) (hn : 0 < n) : D.measure.real (S n) ≤ C/n+D.tariff V * exp (n*δ) := by
    obtain ⟨U,hU,hU',hcard⟩ := hC n hn
    change ((U.image (seriesKey Q.F)).card:ℝ) ≤ exp (n*a) at hcard
    have h1 : 0 ≤ (n:ℝ)*d := mul_nonneg (by positivity) hd.le
    refine (D.light_tiles V h U h1 hcard hU' _).trans (add_le_add hU ?_)
    unfold δ
    exact le_of_eq (by ring_nf)
  refine ⟨d,hd,?_⟩
  filter_upwards [over_squares D.measure S C (D.tariff V) δ (by unfold tariff; positivity)
    hδ hh] with z hz
  filter_upwards [hz] with n hn
  simpa only [S,Set.mem_setOf,Nat.cast_pow,not_lt] using hn


end SIFS

end SimilarityDimension
