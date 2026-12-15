import PadicOverlap.Cell

/-! A finite quantile estimate on inverse square roots. -/
noncomputable section
namespace RealOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
variable {Ω : Type*} [Fintype Ω] (μ : Law Ω)

private lemma sqrt_step {a p z : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) (hz : a+p ≤ z) :
    2 * √a + p / √z ≤ 2 * √(a+p) := by
  rcases hp.eq_or_lt with hp|hp
  · simp [← hp]
  have h := Real.sqrt_le_sqrt (le_add_of_nonneg_right hp.le : a ≤ a+p)
  have h' := Real.sqrt_le_sqrt hz
  have hpos := Real.sqrt_pos.mpr ((add_pos_of_nonneg_of_pos ha hp).trans_le hz)
  rw [← le_sub_iff_add_le', div_le_iff₀ hpos]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt (show 0 ≤ a+p by positivity),
    mul_le_mul_of_nonneg_left (show √a + √(a+p) ≤ 2 * √z by linarith)
      (sub_nonneg.mpr h)]

/-- Domination by a cumulative mass gives the same lower-tail cost as
integration of the inverse square root on a uniform interval. -/
theorem quantile (X F : Ω → ℝ)
    (h : ∀ x, μ.mass (univ.filter fun y => X y ≤ X x) ≤ F x) (E : Finset Ω) :
    ∑ x ∈ E, μ.p x / √(F x) ≤ 2 * √(μ.mass E) := by
  induction E using Finset.strongInductionOn with
  | _ E ih =>
    rcases E.eq_empty_or_nonempty with he|he
    · simp [he]
    obtain ⟨x,hx,hmax⟩ := E.exists_max_image X he
    have hm : μ.mass (E.erase x) + μ.p x = μ.mass E := sum_erase_add _ _ hx
    have hF : μ.mass E ≤ F x :=
      (sum_le_sum_of_subset_of_nonneg (show E ⊆ univ.filter fun y => X y ≤ X x from
        fun y hy => mem_filter.mpr ⟨mem_univ y, hmax y hy⟩) (fun y _ _ => μ.nn y)).trans (h x)
    rw [← sum_erase_add _ _ hx]
    apply le_trans (add_le_add_left (ih _ (erase_ssubset hx)) _)
    simpa only [hm] using sqrt_step (μ.mass_nn (E.erase x)) (μ.nn x) (hm.le.trans hF)

end RealOverlap
