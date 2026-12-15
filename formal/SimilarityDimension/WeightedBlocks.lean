import SimilarityDimension.MixTime
import SimilarityDimension.EnergyPoint

/-! A uniform estimate for a fixed Lipschitz test jointly with arbitrary bounded weights on the block scalars. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Metric MeasureTheory Real Filter Topology
variable {b : ℕ} {f : Spin E → ℝ} {B L δ : ℝ}

variable [FiniteDimensional ℝ E]


theorem blocks_uniform (U : Hub D.K) [CompactSpace U.H] {P C : ℝ} (hp : 0 < P) (hC : 0 < C) :
    ∃ b : ℕ, 0 < b ∧ ∀ᶠ t : ℝ in atTop, ∀ f : Spin E → ℝ,
      StepLip (exp (P*t)) f → (∀ x, |f x| ≤ 1) → ∀ u : Spin E,
      mean (words (D.law b) (mixTime t))
        (fun w => |D.panels (removeH U.H f) (List.ofFn w) u|) ≤ 8*exp (-(C*t)) := by
  obtain ⟨q,hq,he⟩ := energy_point E
  let r := P+C
  have hr : 0 < r := add_pos hp hC
  let M := q*(r+1)+2*C
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨b,hb,ht⟩ := D.tint_fast U hp hM
  refine ⟨b,hb,?_⟩
  filter_upwards [ht,eventually_ge_atTop 1] with t ht hh
  intro f hf h u
  let μ := words (D.law b) (mixTime t)
  let v (w : W (W A b) (mixTime t)) := D.panels (removeH U.H f) (List.ofFn w)
  let Y (w : W (W A b) (mixTime t)) := |v w u|
  have h1 := mean_mono μ fun w => he r t hr hh _ (by positivity)
    (v w) (D.panels_lip hf.remove (List.ofFn w)) u
  rw [mean_left,mean_add,mean_left,mean_const] at h1
  have h2 : mean μ (fun w => energy (v w)) ≤ 12*exp (-(M*t)) := ht f hf h
  have h3 : exp (q*(r+1)*t) * (12*exp (-(M*t))) = 12*exp (-(C*t))^2 := by
    rw [mul_left_comm,←exp_add,sq,←exp_add];unfold M;congr 2;ring
  have h4 : 2*(2*exp (P*t))*exp (-(r*t)) = 4*exp (-(C*t)) := by
    rw [←mul_assoc,show (2:ℝ)*2=4 by norm_num,mul_assoc,←exp_add]
    unfold r;congr 2;ring
  have h5 := (mul_le_mul_of_nonneg_left h2 (exp_pos _).le).trans_eq h3
  rw [h4] at h1
  have h6 : (mean μ Y)^2 ≤ mean μ (fun w => (v w u)^2) := by
    have hs := spread_nn μ Y
    rw [spread_eq] at hs
    simp only [Y,sq_abs] at *
    linarith only [hs]
  refine le_of_sq_le_sq ?_ (by positivity)
  change (mean μ Y)^2 ≤ _
  linarith only [h6,h1,h5,sq_nonneg (exp (-(C*t)))]

end SIFS

end SimilarityDimension
