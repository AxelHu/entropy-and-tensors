import SimilarityDimension.LightStep
import SimilarityDimension.Admissible
import SimilarityDimension.Speed

/-! Stopping at a fixed scale, with a rotating kernel and a uniform moment bound. -/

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

variable {Γ : Set (Submodule ℝ E)} {γ θ t : ℝ}


def favorable (m : ℕ) (V : Submodule ℝ E) (γ θ : ℝ) :=
  mean (D.law m) (fun x => Real.exp (-θ *
    (surprise (D.law m) D.L (D.projectQ V) x - (γ*D.ell x + D.listCost)))) ≤ 1

lemma choose_tilt (m : ℕ) (γ : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ V : Submodule ℝ E,
      γ * (m * D.chi) + D.listCost + 1 ≤ D.proj V m → D.favorable m V γ θ := by
  obtain ⟨θ,hθ,h⟩ := surplus_tilt (X := Label E) (D.law m) D.L
    (fun x => γ*D.ell x + D.listCost)
  refine ⟨θ,hθ,fun V hv => h (D.projectQ V) ?_⟩
  rwa [mean_add,mean_const,mean_left,D.ell_mean]

def lightAt (V : Submodule ℝ E) (n : ℕ) (γ θ c t : ℝ) :=
  Light (D.law n) (D.shadowB V) θ (Real.exp (-t)) (Real.exp (c - γ*t))

lemma light_step (V : Submodule ℝ E) {c : ℝ} (hf : D.favorable m V γ θ)
    (ht : m * D.high ≤ t)
    (hs : ∀ x : W A m, D.lightAt (turn V (D.O x)) n γ θ c (t - D.ell x)) :
    D.lightAt V (m+n) γ θ c t := by
  refine Light.equiv (Fin.appendEquiv m n) (maps_cat D.μ m n) ?_
  refine Light.step (D.law m) (D.law n) (fun p => D.shadowB V (cat p)) D.L (D.projectQ V)
    (fun x => γ * D.ell x) θ (Real.exp (-t)) (c - γ*t) D.listCost
    (D.lists V (fun x => (D.le_high x).trans ht)) hf ?_
  intro x
  have hz := Light.image (hs x) (D.O x) (D.shadowB V x) (D.Lpos x)
  have he : D.L x * Real.exp (-(t-D.ell x)) = Real.exp (-t) := by
    rw [←D.exp_neg_ell,←Real.exp_add,show -D.ell x + -(t - D.ell x) = -t by ring]
  rw [he,mul_sub,sub_sub_eq_add_sub,add_sub_right_comm] at hz
  simp only [shadow_cat]
  exact hz

theorem light_induct (hm : 0 < m)
    (hc : ∀ V ∈ Γ, ∀ U : E ≃ₗᵢ[ℝ] E, turn V U ∈ Γ)
    (hγ : 0 ≤ γ) (hf : ∀ V ∈ Γ, D.favorable m V γ θ)
    (n : ℕ) (V : Submodule ℝ E) (hv : V ∈ Γ) (ht : t ≤ n * D.low) :
    D.lightAt V n γ θ (γ * (m * D.high)) t := by
  induction n using Nat.strong_induction_on generalizing V t with
  | h n ih =>
    by_cases h : t ≤ m * D.high
    · exact Light.trivial (Real.one_le_exp_iff.mpr
        (sub_nonneg.mpr (mul_le_mul_of_nonneg_left h hγ)))
    have hn : m ≤ n := by
      by_contra! hn
      apply h
      exact ht.trans (mul_le_mul (Nat.cast_le.mpr hn.le) D.low_high D.low_pos.le (Nat.cast_nonneg _))
    rw [←Nat.add_sub_of_le hn]
    refine D.light_step V (hf _ hv) (le_of_not_ge h) fun x => ?_
    refine ih (n-m) (by omega) _ (hc V hv _) ?_
    rw [Nat.cast_sub hn,sub_mul]
    exact sub_le_sub ht (D.low_le x)

end SIFS

end SimilarityDimension
