import FixedSlices.Grassmann
import FixedSlices.Tariff

/-! Closedness of invariant directions and the one-sided continuity estimate. -/
noncomputable section
namespace SimilarityDimension.SIFS
open Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (D : SIFS A E)

open FixedSlices

lemma stable_limit {V : ℕ → Submodule ℝ E} {W : Submodule ℝ E}
    (h : Tendsto (fun i => shadow (V i)) atTop (𝓝 (shadow W)))
    (hs : ∀ i, D.Stable (V i)) : D.Stable W := by
  apply (D.stable_iff _).mpr
  intro a x hx
  rw [←zero_shadow] at hx ⊢
  have e := (((D.U a).continuous.tendsto _).comp (shadow_point h x))
  rw [hx,map_zero] at e
  apply tendsto_nhds_unique (shadow_point h (D.U a x))
  refine e.congr' ?_
  filter_upwards with i
  rw [Function.comp_apply,turn_shadow,D.one_turn _ (hs i)]

lemma local_proj {V : ℕ → Submodule ℝ E} {W : Submodule ℝ E}
    (h : Tendsto (fun i => shadow (V i)) atTop (𝓝 (shadow W))) (n : ℕ) :
    ∀ᶠ i in atTop, D.proj W n ≤ D.proj (V i) n + cellFee E (finrank ℝ E + 2) := by
  have he : ∀ᶠ i in atTop, ∀ w : DiagonalDimension.W A n, dist (shadow (V i) (D.P w)) (shadow W (D.P w)) < 1 := by
    rw [eventually_all]
    exact fun w => (shadow_point h (D.P w)).eventually (Metric.ball_mem_nhds _ one_pos)
  filter_upwards [he] with i hi
  unfold proj
  refine CE_upper' _ _ _ _ ?_
  refine reading_fee _ _ (fun x => shadow W (D.P x)) fun x y e => ?_
  have hu : ‖shadow (V i) (D.P y) - shadow (V i) (D.P x)‖ ≤ (finrank ℝ E:ℝ) :=
    bucket_bound (Prod.mk.inj e).2
  have h₁ := dist_triangle (shadow W (D.P y)) (shadow (V i) (D.P y)) (shadow W (D.P x))
  have h₂ := dist_triangle (shadow (V i) (D.P y)) (shadow (V i) (D.P x)) (shadow W (D.P x))
  rw [dist_comm (shadow W (D.P y)) (shadow (V i) (D.P y))] at h₁
  simp only [dist_eq_norm] at hi h₁ h₂
  push_cast
  linarith [hi x,hi y]

end SimilarityDimension.SIFS
