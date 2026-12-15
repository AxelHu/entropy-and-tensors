import ToleranceClocks.Basin

/-! A common strict term of size less than one on the chosen compact convex domain. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma split_square (x y : E) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+b = 1) :
    ‖a • x + b • y‖ ^ 2 =
      a * ‖x‖^2 + b * ‖y‖^2 - a*b*‖x-y‖^2 := by
  rw [norm_add_sq_real,norm_smul,norm_smul,Real.norm_of_nonneg ha,
    Real.norm_of_nonneg hb,real_inner_smul_left,real_inner_smul_right,norm_sub_sq_real]
  rw [show b = 1-a by linarith]
  ring

lemma quadratic {k : ℝ} (hk : 0 < k) :
    StrictConvexOn ℝ Set.univ (fun x : E => k * ‖x‖^2) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ he a b ha hb hs
  have ht : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr he)
  have hh : 0 < k * (a*b*‖x-y‖^2) := by positivity
  simp only [smul_eq_mul,split_square x y ha.le hb.le hs]
  linarith

lemma basement {X : Set E} (hc : IsCompact X) (hn : X.Nonempty) :
    ∃ q : E → ℝ, Continuous q ∧ StrictConvexOn ℝ Set.univ q ∧
      ∀ x ∈ X, 0 ≤ q x ∧ q x < 1 := by
  have h : Continuous (fun x : E => ‖x‖^2) := continuous_norm.pow 2
  obtain ⟨m,_,hm⟩ := hc.exists_isMaxOn hn h.continuousOn
  let k : ℝ := 1 / (1 + ‖m‖^2)
  have hk : 0 < k := by unfold k; positivity
  refine ⟨fun x => k * ‖x‖^2,continuous_const.mul h,quadratic hk,?_⟩
  intro x hx
  refine ⟨by positivity,?_⟩
  have hlt : ‖x‖^2 ≤ ‖m‖^2 := hm hx
  dsimp only [k]
  rw [div_mul_eq_mul_div,one_mul,div_lt_one (by positivity)]
  linarith

end ToleranceClocks
