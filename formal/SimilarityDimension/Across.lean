import SimilarityDimension.Scan

/-! Entropy of a transverse label after giving a coarser ambient cell. -/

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

variable {Γ : Set (Submodule ℝ E)} {k : ℝ}

omit [FiniteDimensional ℝ E] in
lemma first_price {c : ℝ} {X Y : Type*} (g : W A (1+n) → X) (f : W A (1+n) → Y)
    (h : ∀ x : W A 1, c ≤ CE (D.law n) (fun y => g (cat (x,y))) (fun y => f (cat (x,y)))) :
    c ≤ CE (D.law (1+n)) g f := by
  rw [← (maps_cat D.μ 1 n).ce]
  have he := mean_mono (D.law 1) h
  rw [mean_const] at he
  refine he.trans ?_
  have hh := CE_coarse (indep (D.law 1) (D.law n))
    (finer Prod.fst (fun w => g (cat w))) (fun w => g (cat w)) (fun w => f (cat w))
    (fun _ _ e => (Prod.mk.inj e).2)
  rw [CE_on_fst] at hh
  exact hh

theorem Good.transverse {D : SIFS A E} (h : D.Good Γ k)
    (hc : ∀ V ∈ Γ, ∀ U : E ≃ₗᵢ[ℝ] E, turn V U ∈ Γ) :
    ∃ C : ℝ, ∀ (n : ℕ) (b t : ℝ), D.high ≤ b → b-D.high ≤ t → t ≤ n * D.low →
    ∀ V ∈ Γ, ∀ (U : E ≃ₗᵢ[ℝ] E) (z w : E),
    k*b-C ≤ CE (D.law n) (D.scan U z (t-b) ⊥) (D.scan U w t V) := by
  obtain ⟨C,hC,he⟩ := h.floor (Label E) (finrank ℝ E)
  refine ⟨C + |k| * D.high + cellFee E (2*D.radius),fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro b t hb ht hn V hv U z w
    by_cases hs : t ≤ b
    · have hh := he V hv n t ((sub_nonneg.mpr hb).trans ht) hn (D.scan U w t V)
        (fun x y e => D.scan_small e)
      have hg := D.scan_bound n U z (sub_nonpos.mpr hs)
      have hh' := H_from (D.law n) (D.scan U z (t-b) ⊥) (D.scan U w t V) le_rfl
      linarith [mul_le_mul_of_nonneg_right (le_abs_self k) (sub_nonneg.mpr hs),
        mul_le_mul_of_nonneg_left (show b-t ≤ D.high by linarith) (abs_nonneg k)]
    have hp : 0 < n := by
      by_contra! e
      rw [Nat.eq_zero_of_le_zero e,Nat.cast_zero,zero_mul] at hn
      linarith [D.high_pos]
    obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    rw [Nat.succ_eq_add_one,Nat.add_comm l 1]
    apply D.first_price
    intro x
    simp only [scan_cat,turn_bot, show t-b-D.ell x = t-D.ell x-b by ring]
    have h₁ := D.low_le x
    have h₂ := D.le_high x
    simp only [Nat.cast_one,one_mul] at h₁ h₂
    rw [Nat.cast_succ] at hn
    exact ih l (by omega) b _ hb (by linarith) (by linarith) _ (hc _ hv _) _ _ _

end SIFS

end SimilarityDimension
