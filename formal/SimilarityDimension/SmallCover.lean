import SimilarityDimension.Energy

/-! A purely metric volume bound by repeatedly covering the operator unit ball. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module Filter Topology Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {K : Subgroup (Spin E)} {X Y : Op E} {t : ℝ}

variable {H : Subgroup (Spin E)} {r : ℝ}

open MeasureTheory Real
variable {u v : Spin E} {f g : Spin E → ℝ} {B δ L : ℝ}


theorem small_cover (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    ∃ q : ℕ, ∀ n : ℕ, ∃ T : Finset F, T.card ≤ q^n ∧
      ∀ x : F, ‖x‖ ≤ 1 → ∃ z ∈ T, ‖x-z‖ ≤ exp (-(n:ℝ)) := by
  obtain ⟨S,_,hs,hc⟩ := (isCompact_closedBall (0:F) 1).finite_cover_balls (exp_pos (-1))
  let t := hs.toFinset
  refine ⟨t.card,fun n => ?_⟩
  induction n with
  | zero => exact ⟨{0},by simp,fun x hx => ⟨0,by simp,by simpa using hx⟩⟩
  | succ n ih =>
    obtain ⟨T,hT,h⟩ := ih
    let d := exp (-(n:ℝ))
    have hd : 0 < d := exp_pos _
    let v (p : F × F) := p.1 + d • p.2
    refine ⟨(T ×ˢ t).image v,card_image_le.trans ?_,fun x hx => ?_⟩
    · rw [card_product,pow_succ]
      exact Nat.mul_le_mul_right _ hT
    obtain ⟨y,hy,hh⟩ := h _ hx
    have hl : d⁻¹ • (x-y) ∈ closedBall (0:F) 1 := by
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hd.le),
        inv_mul_le_iff₀ hd,mul_one]
      exact hh
    obtain ⟨z,hz,hz'⟩ := Set.mem_iUnion₂.mp (hc hl)
    refine ⟨v (y,z),mem_image_of_mem v (mem_product.mpr ⟨hy,hs.mem_toFinset.mpr hz⟩),?_⟩
    rw [show x-v (y,z)=d • (d⁻¹ • (x-y)-z) by
      rw [smul_sub,smul_inv_smul₀ hd.ne'];unfold v; dsimp; abel,
      norm_smul,Real.norm_of_nonneg hd.le,Nat.cast_succ,neg_add,Real.exp_add]
    rw [mem_ball,dist_eq_norm] at hz'
    exact mul_le_mul_of_nonneg_left hz'.le hd.le

theorem spin_cover :
    ∃ q : ℕ, ∀ n : ℕ, ∃ T : Finset (Spin E), T.card ≤ q^n ∧
      ∀ x : Spin E, ∃ z ∈ T, dist x z ≤ 2 * exp (-(n:ℝ)) := by
  obtain ⟨q,hq⟩ := small_cover (Op E)
  refine ⟨q,fun n => ?_⟩
  obtain ⟨T,hT,hh⟩ := hq n
  have aux (y : Op E) : ∃ u : Spin E, ∀ x : Spin E, ‖mat x-y‖ ≤ exp (-(n:ℝ)) →
      dist x u ≤ 2 * exp (-(n:ℝ)) := by
    by_cases he : ∃ x : Spin E, ‖mat x-y‖ ≤ exp (-(n:ℝ))
    · obtain ⟨u,hu⟩ := he
      refine ⟨u,fun x hx => ?_⟩
      rw [spin_dist]
      refine (norm_sub_le_norm_sub_add_norm_sub _ y _).trans ?_
      rw [norm_sub_rev y]
      linarith
    exact ⟨1,fun x hx => (he ⟨x,hx⟩).elim⟩
  choose v hv using aux
  refine ⟨T.image v,card_image_le.trans hT,fun x => ?_⟩
  obtain ⟨y,hy,hl⟩ := hh _ (mat_le x)
  exact ⟨_,mem_image_of_mem _ hy,hv _ _ hl⟩

end SimilarityDimension
