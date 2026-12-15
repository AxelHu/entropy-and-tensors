import SimilarityDimension.DownEntropy

/-! The quotient by the largest saturated direction is strict; saturation costs its exact rank tariff. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Filter Topology

lemma Thin.line {f : ℕ → ℝ} (h : Thin f) {x : ℝ} (he : ∀ n : ℕ, n*x ≤ f n) :
    x ≤ 0 := by
  refine ge_of_tendsto h ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  rw [le_div_iff₀ (Nat.cast_pos.mpr hn),mul_comm]
  exact he n


variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

open Submodule
variable (V : Submodule ℝ E) (h : D.Stable V)

lemma down_tariff : D.s ≤ (D.down V h).s + finrank ℝ V * D.chi := by
  let Q := D.down V h
  have ht := (thin_error D.reading_limit).add (Thin.const
    (Q.toll + cellFee E (finrank ℝ Vᗮ) + D.loss))
  rw [←sub_nonpos]
  refine ht.line fun n => ?_
  unfold errorAt
  linarith only [D.deletion V n,D.down_lower V h n,Q.reading_upper n]

lemma down_tight (hv : D.Saturated V) :
    D.s = (D.down V h).s + finrank ℝ V * D.chi := by
  let Q := D.down V h
  unfold Saturated at hv
  refine (D.down_tariff V h).antisymm ?_
  rw [←sub_nonpos]
  have ht := (thin_error Q.reading_limit).add
    (hv.add (Thin.const (cellFee Vᗮ (finrank ℝ E) + D.toll - D.loss)))
  refine ht.line fun n => ?_
  unfold errorAt slack
  linarith only [D.down_upper V h n,D.reading_upper n]

lemma pre_saturated (hv : D.Saturated V) (W : Submodule ℝ Vᗮ)
    (hw : (D.down V h).Saturated W) : D.Saturated (pre V W) := by
  let Q := D.down V h
  unfold Saturated at hv hw
  have ht := (hv.add hw).add (Thin.const (cellFee Vᗮ (finrank ℝ E) +
    cellFee E (finrank ℝ Vᗮ) - Q.loss))
  refine ht.sandwich (D.slack_nn _) fun n => ?_
  have hr : (finrank ℝ (pre V W):ℝ) ≤ finrank ℝ V + (finrank ℝ W:ℝ) := by
    exact_mod_cast pre_rank V W
  have he := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hr D.chi_pos.le) (Nat.cast_nonneg (α:=ℝ) n)
  unfold slack
  rw [down_chi]
  linarith only [D.down_twice V h W n,D.down_upper V h n,he]

lemma down_strict (hv : D.Saturated V) (hm : ∀ W, D.Saturated W → W ≤ V) :
    (D.down V h).Strict :=
  fun W _ hw => pre_bot V W (hm _ (D.pre_saturated V h hv W hw))


end SIFS

end SimilarityDimension
