import SimilarityDimension.Magnify

/-! A scene viewed transversely to any chosen nonzero direction. -/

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

omit [FiniteDimensional ℝ E] in
lemma on_lines {v : E} (hv : v ≠ 0) : line v ∈ lines E := by
  refine ⟨‖v‖⁻¹ • v,by simp [norm_smul,hv],?_⟩
  exact (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr
    (inv_ne_zero (norm_ne_zero_iff.mpr hv))) v).symm

variable {D} {r M η : ℝ}

lemma Scene.transverse (hc : D.Scene X α β R) (ha : 0 < α)
    (hr : 2*C+R ≤ α*r) {v : E} (hv : v ≠ 0)
    (hg : ∀ V ∈ lines E, ∃ G : W A m → Prop,
      pct (D.law m) (fun w => ¬ G w) ≤ η ∧ Narrow (D.law m) (D.shadowB V) G r M) :
    ∃ G : W A m → Prop, pct (D.law m) (fun w => ¬G w) ≤ η ∧
      Narrow (D.law m) (fun w => shadow (line v) (X w)) G C M := by
  obtain ⟨U,t,ht,_,hh⟩ := hc
  let V := turn (line v) U
  have hv' : V ∈ lines E := by
    rw [show V = _ from turn_line v U]
    exact on_lines (by simpa using hv)
  obtain ⟨G,hg',he⟩ := hg V hv'
  refine ⟨G,hg',fun z => ?_⟩
  let Y (x : W A m) := shadow (line v) (X x)
  by_cases hx : ∃ x, ‖Y x-z‖ ≤ C
  · obtain ⟨x,hx⟩ := hx
    refine le_trans (pct_mono _ fun y hy => ⟨hy.1,?_⟩) (he (D.shadowB V x))
    have h1 : ‖Y y-Y x‖ ≤ C+C := (norm_sub_le_norm_sub_add_norm_sub _ z _).trans
      (add_le_add hy.2 ((norm_sub_rev _ _).le.trans hx))
    have h2 := (shadow_bound (line v) _).trans (hh y x)
    rw [map_sub,map_sub,map_smul,turn_shadow,map_sub] at h2
    have h3 := norm_le_norm_sub_add (t • U (D.shadowB V y - D.shadowB V x)) (Y y-Y x)
    rw [norm_smul,Real.norm_of_nonneg (ha.le.trans ht),U.norm_map,norm_sub_rev (t • _)] at h3
    refine (mul_le_mul_iff_right₀ ha).mp (le_trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _)) ?_)
    exact h3.trans ((add_le_add h2 h1).trans (by linarith))
  rw [pct_none _ (fun x h => hx ⟨x,h.2⟩)]
  exact (pct_nn _ _).trans (he 0)

end SIFS

end SimilarityDimension
