import DiagonalDimension.Gap

/-! The uniform perturbation theorem for every strict Bernoulli projection. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap
universe u v

variable {A I : Type*} [Fintype A] {m n : ℕ}

namespace DIFS
variable (D : DIFS A I)

variable [Fintype I]

open Filter Topology

def Tiny {Γ J : Type*} [Fintype Γ] (ν : J → Law Γ) (Y : J → Γ → I → ℝ) (ε : ℝ) :=
    ∀ j x y, 0 < (ν j).p x → 0 < (ν j).p y → ∀ i, |Y j x i - Y j y i| ≤ ε

def Grows (S : Finset I) (k n : ℕ) (δ ε v₀ : ℝ) :=
  ∀ {Γ : Type u} {J : Type v} [Fintype Γ] [Fintype J] [DecidableEq J]
    (ν : J → Law Γ) (Y : J → Γ → I → ℝ), Tiny ν Y ε →
    (∃ j ∈ S, v₀ ≤ axisV (joint ν) (tally Y univ) j) →
    D.F S n + δ * n ≤ D.N S (joint ν) (tally Y univ) (n+k)

/-- Common entropy gain for all independent perturbations with a
nonzero second-moment floor. No uniform bound on the number of
increments is needed. -/
theorem growth (S : Finset I) (sep : D.Separate) (hs : D.Strict S) :
    ∃ k : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ v₀ : ℝ, 0 < v₀ →
    ∀ᶠ n : ℕ in atTop, ∃ ε : ℝ, 0 < ε ∧ D.Grows S k n δ ε v₀ := by
  obtain ⟨B,c,hc,hf⟩ := D.spanning sep
  obtain ⟨δ,hδ,hgap⟩ := D.gap S hs (D.tariff B) (D.tariff_nn B)
  refine ⟨depth B,δ,hδ,fun v₀ hv => ?_⟩
  let C := D.tariff B * (D.cost + fee I (2*1+1) + fee I 2) +
    (D.entropyCost B c + fee I 2 + fee I (Fintype.card B+1) - Real.log (Real.sqrt v₀))
  filter_upwards [D.block_gap S hgap C] with n hn
  obtain ⟨ε,hε,hε'⟩ := D.input_radius B n
  refine ⟨ε,hε,?_⟩
  intro Γ J _ _ _ ν Y hy hh
  obtain ⟨j,hj,hj'⟩ := hh
  have hm (x : W A n) : D.Mild B (joint ν) (tally Y univ) (D.L x) :=
    D.mild_sum B ν Y (D.L x) fun a b e hb he w i => hε' x w i _ (hy a b e hb he i)
  have h := D.gain_lower B (joint ν) (tally Y univ) n hc hf hm hv j hj' S
  by_contra! ht
  have hr := mul_le_mul_of_nonneg_left ht.le (D.tariff_nn B)
  have hn' := hn j hj
  unfold C at hn'
  unfold budget at h
  linarith

end DIFS

end DiagonalDimension
