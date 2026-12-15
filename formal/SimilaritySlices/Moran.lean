import SimilarityDimension.Dimensions

/-! Existence and uniqueness of the nonnegative similarity exponent. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Filter Topology

theorem similarity_exponent {A : Type*} [Fintype A] [Nonempty A] (r : A → ℝ)
    (hp : ∀ a, 0 < r a) (hr : ∀ a, r a < 1) :
    ∃! s : ℝ, 0 ≤ s ∧ ∑ a, r a ^ s = 1 := by
  let g (s : ℝ) := ∑ a, r a ^ s
  have hm : StrictAnti g := fun _ _ h => sum_lt_sum_of_nonempty univ_nonempty
    (fun a _ => Real.rpow_lt_rpow_of_exponent_gt (hp a) (hr a) h)
  have hc : Continuous g := continuous_finset_sum _ (fun a _ =>
    Real.continuous_const_rpow (hp a).ne')
  have ht : Tendsto (fun n : ℕ => g n) atTop (𝓝 0) := by
    simpa only [g,Real.rpow_natCast,sum_const_zero] using tendsto_finset_sum
      (f:=fun a (n : ℕ) => (r a)^n) (a:=fun _ => (0:ℝ)) univ
      (fun a _ => tendsto_pow_atTop_nhds_zero_of_lt_one (hp a).le (hr a))
  have h₀ : 1 ≤ g 0 := by
    simp only [g,Real.rpow_zero,sum_const,card_univ,nsmul_eq_mul,mul_one]
    exact_mod_cast Fintype.card_pos (α:=A)
  obtain ⟨n,hn⟩ := (ht.eventually_lt_const zero_lt_one).exists
  obtain ⟨s,hs,hg⟩ := intermediate_value_Icc' (Nat.cast_nonneg (α:=ℝ) n)
    hc.continuousOn (show (1:ℝ) ∈ Set.Icc (g n) (g 0) from ⟨hn.le,h₀⟩)
  exact ⟨s,⟨hs.1,hg⟩,fun _ h => hm.injective (h.2.trans hg.symm)⟩

end SimilarityDimension
