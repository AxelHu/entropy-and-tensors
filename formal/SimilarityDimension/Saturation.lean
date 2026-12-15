import SimilarityDimension.Slack

/-! A unique largest saturated kernel, automatically invariant. -/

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

variable (V : Submodule ℝ E)

omit [FiniteDimensional ℝ E] in
def Stable := ∀ n : ℕ, ∀ x : W A n, turn V (D.O x) = V

def Strict := ∀ V : Submodule ℝ E, D.Stable V → D.Saturated V → V = ⊥

theorem largest :
    ∃ V : Submodule ℝ E, D.Saturated V ∧
      (∀ W, D.Saturated W → W ≤ V) ∧ D.Stable V := by
  let P (n : ℕ) := ∃ V : Submodule ℝ E, D.Saturated V ∧ finrank ℝ V = n
  have hp : P 0 := ⟨⊥,D.bot_saturated,finrank_bot ℝ E⟩
  obtain ⟨V,hv,he⟩ := Nat.findGreatest_spec (Nat.zero_le (finrank ℝ E)) hp
  have hmax (W : Submodule ℝ E) (hw : D.Saturated W) : W ≤ V := by
    have hz : P (finrank ℝ ↥(V ⊔ W)) := ⟨_,D.sup_saturated hv hw,rfl⟩
    have hr := Nat.le_findGreatest (Submodule.finrank_le _) hz
    rw [←he] at hr
    exact sup_eq_left.mp (Submodule.eq_of_le_of_finrank_le le_sup_left hr).symm
  refine ⟨V,hv,hmax,fun n x => Submodule.eq_of_le_of_finrank_le
    (hmax _ (D.turn_saturated V hv x)) ?_⟩
  rw [turn_dim]

lemma Strict.drop {D : SIFS A E} (hs : D.Strict) (h : D.Saturated V) : V = ⊥ := by
  obtain ⟨W,hw,hm,ht⟩ := D.largest
  exact bot_unique ((hm V h).trans_eq (hs W ht hw))

lemma proj_gain (hs : D.Strict) (hv : V ≠ ⊥) (b : ℝ) : ∃ n : ℕ,
    n * (D.s - finrank ℝ V * D.chi) + b < D.proj V n := by
  by_contra! h
  exact hv (hs.drop V (D.saturated_of_bound V b h))

lemma dim_cap : D.dim ≤ finrank ℝ E := by
  rw [dim,div_le_iff₀ D.chi_pos]
  open Filter Topology in
    have ht := (tendsto_const_div_atTop_nhds_zero_nat D.loss).const_add
      ((finrank ℝ E:ℝ)*D.chi)
    rw [add_zero] at ht
    refine le_of_tendsto_of_tendsto D.reading_limit ht ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have h := div_le_div_of_nonneg_right (D.deletion ⊤ n) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    simpa only [proj_top,zero_add,finrank_top,add_div,
      mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hn : (0:ℝ) < n).ne'] using h

end SIFS

end SimilarityDimension
