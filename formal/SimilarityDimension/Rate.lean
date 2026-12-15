import SimilarityDimension.Split
import SimilarityDimension.Clock

/-! The natural entropy dimension and the exact upper bound. -/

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

lemma reading_sub : Subadditive (fun n => D.toll - D.reading n) := by
  intro m n
  dsimp
  linarith [D.reading_super m n]

lemma reading_bdd : BddBelow (Set.range fun n : ℕ => (D.toll - D.reading n) / n) := by
  refine ⟨-D.h,?_⟩
  rintro _ ⟨n,rfl⟩
  by_cases he : n = 0
  · simpa [he,h] using H_ge D.μ id
  · rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero he))]
    linarith [D.reading_cap n,D.toll_nn]

def s := -D.reading_sub.lim

def dim := D.s / D.chi

theorem reading_limit : Tendsto (fun n : ℕ => D.reading n / n) atTop (𝓝 D.s) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat D.toll).sub
    (D.reading_sub.tendsto_lim D.reading_bdd)
  simpa only [sub_div,sub_sub_cancel,zero_sub,s] using h

lemma reading_upper (n : ℕ) : D.reading n ≤ n*D.s + D.toll := by
  by_cases hn : n = 0
  · simpa [hn] using (D.reading_cap 0).trans (by simpa using D.toll_nn :
      (0:ℕ)*D.h ≤ (0:ℕ)*D.s + D.toll)
  have h := D.reading_sub.lim_le_div D.reading_bdd hn
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))] at h
  unfold s
  linarith

lemma s_nn : 0 ≤ D.s :=
  ge_of_tendsto' D.reading_limit (fun n => div_nonneg (D.reading_nn n) (Nat.cast_nonneg _))

lemma s_exact : D.s ≤ D.rate :=
  le_of_tendsto_of_tendsto' D.reading_limit D.exact_limit
    (fun n => div_le_div_of_nonneg_right (D.reading_exact n) (Nat.cast_nonneg _))

lemma dim_nn : 0 ≤ D.dim := div_nonneg D.s_nn D.chi_pos.le

lemma dim_chi : D.dim * D.chi = D.s := div_mul_cancel₀ _ D.chi_pos.ne'

lemma dim_exact : D.dim ≤ D.rate / D.chi :=
  div_le_div_of_nonneg_right D.s_exact D.chi_pos.le


end SIFS

end SimilarityDimension
