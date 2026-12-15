import PlaneDiameter.Width

/-! A compact convex maximizer of constant width one is the entire solid, not merely a subset. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

lemma maximal_width {X : Set ℂ} (h : ∀ x∈X, ∀ y∈X, dist x y ≤ 1)
    (hw : WidthOne X) (hc : IsCompact X) (hv : Convex ℝ X)
    {z : ℂ} (hz : ∀ x∈X, dist z x ≤ 1) : z ∈ X := by
  obtain ⟨o,ho,_⟩ := hw 0
  obtain ⟨v,hv',hu⟩ := hc.exists_isMinOn ⟨o,ho⟩ (continuous_const.dist continuous_id).continuousOn
    (f:=fun x => dist z x)
  by_contra hi
  let r := ‖z-v‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr (by rintro rfl; exact hi hv'))
  have hp : 0 < 1+r := by positivity
  let u := (r⁻¹ : ℝ) • (z-v)
  have h1 : ‖u‖=1 := by
    rw [show u = (r⁻¹ : ℝ) • (z-v) from rfl,smul_norm,Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ hr.ne'
  obtain ⟨x,hx,y,hy,hd⟩ := any_direction h hw h1
  have hi' : r • (x-y) = z-v := by
    rw [hd]
    unfold u
    erw [smul_smul,mul_inv_cancel₀ hr.ne',one_smul]
  have e : 1/(1+r)+r/(1+r)=1 := by field_simp
  have hl := hu (hv hv' hx (by positivity : 0 ≤ 1/(1+r)) (by positivity : 0 ≤ r/(1+r)) e)
  have h₁ : z - ((1/(1+r)) • v + (r/(1+r)) • x) = (r/(1+r)) • (z-y) := by
    rw [Complex.real_smul] at hi'
    simp only [Complex.real_smul]
    push_cast
    have hn : (1:ℂ)+r ≠ 0 := by exact_mod_cast hp.ne'
    field_simp
    linear_combination -hi'
  change dist z v ≤ dist z _ at hl
  rw [dist_eq_norm,dist_eq_norm,h₁,smul_norm,Real.norm_of_nonneg (by positivity),← dist_eq_norm z y] at hl
  have h₂ := hl.trans (mul_le_mul_of_nonneg_left (hz y hy) (by positivity))
  rw [mul_one] at h₂
  exact (not_lt.mpr (show r ≤ r/(1+r) from h₂)) ((div_lt_iff₀ hp).mpr (by nlinarith))

theorem unique {X : Set ℂ} (ht : Tests)
    (h : ∀ x∈X, ∀ y∈X, dist x y ≤ 1) (hw : WidthOne X)
    (hc : IsCompact X) (hv : Convex ℝ X) (he : price X = price reuleaux) :
    ∃ c a, aligned c a '' X = reuleaux := by
  obtain ⟨o,ho,_⟩ := hw 0
  obtain ⟨c,d,hk⟩ := equality ht ⟨o,ho⟩ h he
  refine ⟨c,d,Set.Subset.antisymm (Set.image_subset_iff.mpr (fun x hx => hk x hx)) ?_⟩
  intro z hz
  let y := turn (-d)*z+c
  have hy : aligned c d y=z := by
    rw [aligned,show y=turn (-d)*z+c from rfl,add_sub_cancel_right,←mul_assoc,unrotate,one_mul]
  refine ⟨y,maximal_width h hw hc hv ?_,hy⟩
  intro x hx
  rw [←aligned_isom c d,hy]
  exact unit_diameter _ hz _ (hk x hx)
