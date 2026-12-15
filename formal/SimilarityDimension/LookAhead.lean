import SimilarityDimension.Rejection

/-! Choosing one separation and risk exponent before the list, look-ahead or block length is known. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Real Metric Topology Filter
variable {a b s t h R C α β : ℝ} {X Y : W A m → E}

open Module
variable [FiniteDimensional ℝ E]

variable {H : Subgroup (Spin E)} {δ c L : ℝ} {k : ℕ}

variable {D} {z : E} {η M : ℝ}

variable {g j l f : ℕ} {τ : ℝ} {x y u v : W A n} {V : Submodule ℝ E}

variable {d K : ℝ}

lemma grain_grows : Tendsto grain atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const (by linarith [octave_pos] : 0 < log 4/4)

omit [FiniteDimensional ℝ E] in
lemma pricing (hd : 0 < d) (hc : 0 < c) (hδ : 0 < δ) (D : SIFS A E) :
    ∃ τ : ℝ, 0 < τ ∧ 128*τ ≤ δ/4*(log 4/4) ∧
      ∀ᶠ l : ℕ in atTop, exp (16*τ*l) * (exp (-(d*grain l))+exp (-(c*grain l))) ≤ 1/4 ∧
        D.falseCost δ (grain l) ≤ exp (-(32*τ*l)) := by
  let a := min (min d c) (δ/4)
  have ha : 0 < a := by unfold a; positivity
  have h1 : a ≤ d := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : a ≤ c := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : a ≤ δ/4 := min_le_right _ _
  let τ := a*(log 4/4)/128
  have h4 : 0 < log 4/4 := by linarith [octave_pos]
  have hτ : 0 < τ := by unfold τ; positivity
  have he : 128*τ = a*(log 4/4) := by unfold τ;ring
  refine ⟨τ,hτ,he.trans_le (mul_le_mul_of_nonneg_right h3 h4.le),?_⟩
  filter_upwards [grain_grows.eventually
    (late_small (by linarith : 0 < a/2) (by norm_num : (0:ℝ) < 1/8)),
    grain_grows.eventually (late_decay (by linarith : a < δ)
      ((crowd E (D.blur+finrank ℝ E))^2))] with l h5 h6
  have h7 : 128*τ*l = a*grain l := by rw [he,grain];ring
  have h8 : 0 ≤ τ*l := by positivity
  have h9 := grain_nn l
  constructor
  · rw [mul_add,←exp_add,←exp_add]
    have hh (x : ℝ) (hx : a ≤ x) : exp (16*τ*l+ -(x*grain l)) ≤ 1/8 :=
      (exp_le_exp.mpr (by linarith only [h7,h8,mul_le_mul_of_nonneg_right hx h9])).trans h5
    linarith only [hh d h1,hh c h2]
  exact h6.trans (exp_le_exp.mpr (by linarith only [h7,h8]))

end SIFS

end SimilarityDimension
