import SimilarityDimension.LocalGain

/-! On a strict system no hyperplane projection loses a whole dimension, uniformly. -/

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

lemma block_to_all {N : ℕ} {a : ℝ}
    (h : ∀ v : E, ‖v‖ = 1 → ∃ m : ℕ, 0 < m ∧ m ≤ N ∧
      m * a + D.toll ≤ D.proj (line v) m) (n : ℕ) (v : E) (hv : ‖v‖ = 1) :
    n * a - N * |a| ≤ D.proj (line v) n := by
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    obtain ⟨m,hm,hN,he⟩ := h v hv
    by_cases hn : n < m
    · refine le_trans ?_ (D.proj_nn _ _)
      exact sub_nonpos.mpr ((mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg n)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hn.le.trans hN)) (abs_nonneg _)))
    have hg : ∀ w : W A m,
        ↑(n-m) * a - N * |a| ≤ D.proj (turn (line v) (D.O w)) (n-m) := by
      intro w
      rw [turn_line]
      exact ih _ (by omega) _ (by rw [LinearIsometryEquiv.norm_map,hv])
    have hh := mean_mono (D.law m) hg
    rw [mean_const,Nat.cast_sub (not_lt.mp hn)] at hh
    have hz := D.proj_super (line v) m (n-m)
    rw [Nat.add_sub_of_le (not_lt.mp hn)] at hz
    linarith

theorem uniform_gain (hs : D.Strict) : ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
    ∀ n : ℕ, ∀ v : E, ‖v‖ = 1 →
    n * ((D.dim - 1 + ρ) * D.chi) - C ≤ D.proj (line v) n := by
  obtain ⟨N,h⟩ := D.short_gain hs
  let ρ : ℝ := (N+1:ℝ)⁻¹ / D.chi
  have hp : 0 < ρ := div_pos (by positivity) D.chi_pos
  refine ⟨ρ,N * |(D.dim - 1 + ρ) * D.chi|,hp,by positivity,
    D.block_to_all ?_⟩
  intro v hv
  obtain ⟨m,hm,hN,he⟩ := h v hv
  refine ⟨m,hm,hN,le_trans ?_ he.le⟩
  have ha : (m:ℝ) * (N+1:ℝ)⁻¹ ≤ 1 := by
    rw [←div_eq_mul_inv,div_le_one (by positivity)]
    exact (Nat.cast_le.mpr hN).trans (le_add_of_nonneg_right zero_le_one)
  rw [add_mul,sub_mul,D.dim_chi,one_mul,show ρ * D.chi = _ from div_mul_cancel₀ _ D.chi_pos.ne']
  linarith

end SIFS

end SimilarityDimension
