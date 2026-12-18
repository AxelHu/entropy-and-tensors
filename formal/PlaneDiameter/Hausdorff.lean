import PlaneDiameter.Shape
import PlaneDiameter.Dented
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! The Hausdorff stability conclusion of the Finch paper:
control of every arc label leads to a two-sided metric estimate,
without assuming the variable enclosure has constant width. -/
noncomputable section
namespace PlaneDiameter.Hausdorff
open Set Complex Metric
open scoped Real Pointwise

/-- A radial label moving linearly in the angle has the sum of the
angular and radial speed bounds. -/
lemma radial_motion (x m θ : ℝ) (hθ : θ ∈ Icc (0:ℝ) π) :
    ‖radial (x+m*θ) (beta θ)-radial x (beta 0)‖ ≤
      (29/50*|m|+1/18)*θ := by
  have hβ := beta_ok hθ
  have hβ0 := beta_ok (show (0:ℝ) ∈ Icc (0:ℝ) π from ⟨le_rfl,Real.pi_pos.le⟩)
  have he : radial (x+m*θ) (beta θ)-radial x (beta 0) =
      radius (beta θ) • (turn (x+m*θ)-turn x) +
      (radius (beta θ)-radius (beta 0)) • turn x := by unfold radial; module
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [PlaneDiameter.smul_norm,PlaneDiameter.smul_norm,Real.norm_eq_abs,
    Real.norm_eq_abs,norm_turn,mul_one]
  have ha := mul_le_mul (radius_abs hβ) (move x (x+m*θ) m θ rfl)
    (norm_nonneg _) (by norm_num : 0≤(29:ℝ)/50)
  have hb := radius_lip hβ hβ0
  have hB : beta 0-beta θ = θ/6 := by unfold beta; ring
  rw [abs_of_nonneg hθ.1] at ha
  -- radius_lip reads its second argument minus the first.
  rw [hB,abs_of_nonneg (div_nonneg hθ.1 (by norm_num))] at hb
  rw [abs_sub_comm] at hb
  linarith only [ha,hb]

lemma xArc_motion {k : Param} (hk : Triangle k) (j : Fin 3) {t θ : ℝ}
    (ht : |t|≤1) (hθ : θ∈Icc (0:ℝ) π) :
    dist (xArc k j t θ) (xArc k j t 0) ≤ θ := by
  rw [dist_eq_norm,xArc,xArc,mul_zero,add_zero,mul_zero,add_zero]
  rw [show turn (center j + t*π/6 + innerSlope k j t*θ) -
      radial (center j + slope k j*θ) (beta θ) -
      (turn (center j + t*π/6) - radial (center j) (beta 0)) =
      (turn (center j + t*π/6 + innerSlope k j t*θ)-turn (center j+t*π/6)) -
      (radial (center j + slope k j*θ) (beta θ)-radial (center j) (beta 0)) by abel]
  refine (norm_sub_le _ _).trans ?_
  have ha := move (center j+t*π/6) _ (innerSlope k j t) θ rfl
  rw [abs_of_nonneg hθ.1] at ha
  have h₁ := mul_le_mul_of_nonneg_right (inner_small hk j ht) hθ.1
  have h₂ := mul_le_mul_of_nonneg_right (slope_small hk j) hθ.1
  have hb := radial_motion (center j) (slope k j) θ hθ
  nlinarith only [ha,h₁,h₂,hb,hθ.1]

lemma yArc_motion {k : Param} (hk : Triangle k) (j : Fin 3) {t θ : ℝ}
    (ht : t∈Icc (0:ℝ) 1) (hθ : θ∈Icc (0:ℝ) π) :
    dist (yArc k j t θ) (yArc k j t 0) ≤ θ := by
  rw [dist_eq_norm,yArc,yArc,mul_zero,add_zero]
  have ha := radial_motion (center j+π/3) (outer k j t) θ hθ
  have hb := mul_le_mul_of_nonneg_right (outer_small hk j ht) hθ.1
  nlinarith only [ha,hb,hθ.1]

lemma close_to_reference {k : Param} (hk : Triangle k) {θ : ℝ} (hθ : θ∈Icc (0:ℝ) π)
    {z : ℂ} (hz : z ∈ body k θ) : ∃ y ∈ reuleaux, dist z y ≤ θ := by
  by_cases hP : θ=π
  · have h0 : (0:ℂ) ∈ reuleaux := by
      intro j
      rw [dist_zero_left,vertex,spoke,norm_neg,norm_mul,norm_turn,norm_real,mul_one,
        Real.norm_of_nonneg (by positivity),←radius_circ]
      exact (radius_range (show phase (π/6) from ⟨by positivity,le_rfl⟩)).2.trans (by norm_num)
    refine ⟨0,h0,?_⟩
    rw [dist_zero_right]
    exact hz.1.trans (by rw [hP,beta,sub_self,zero_div,radius,Real.cos_zero,mul_one]; linarith [Real.pi_gt_three])
  have hp : 0 < beta θ := by unfold beta; linarith [lt_of_le_of_ne hθ.2 hP]
  let T := reuleaux + closedBall (0:ℂ) θ
  have hT : Convex ℝ T := roundness.2.1.add (convex_closedBall _ _)
  have hSub : trace k θ ⊆ T := by
    rintro z ⟨j,t,⟨ht,rfl⟩|⟨ht,rfl⟩⟩
    · have hj : xArc k j t 0 ∈ trace k 0 := ⟨j,t,Or.inl ⟨ht,rfl⟩⟩
      rw [zero_trace] at hj
      refine ⟨xArc k j t 0,core_subset hj,xArc k j t θ-xArc k j t 0,?_,by abel⟩
      rw [mem_closedBall,dist_zero_right,←dist_eq_norm]
      exact xArc_motion hk j ht hθ
    · have hj : yArc k j t 0 ∈ trace k 0 := ⟨j,t,Or.inr ⟨ht,rfl⟩⟩
      rw [zero_trace] at hj
      refine ⟨yArc k j t 0,core_subset hj,yArc k j t θ-yArc k j t 0,?_,by abel⟩
      rw [mem_closedBall,dist_zero_right,←dist_eq_norm]
      exact yArc_motion hk j ht hθ
  have hMem : z ∈ T := convexHull_min hSub hT (enclosed (beta_ok hθ) hp hz)
  obtain ⟨y,hy,w,hw,rfl⟩ := hMem
  refine ⟨y,hy,?_⟩
  simpa only [dist_eq_norm,add_sub_cancel_left,dist_zero_right,mem_closedBall,sub_zero] using hw

/-- Quantitative completion of the diameter condition for a compact
convex body of width one. -/
lemma width_near {X : Set ℂ} (h : ∀ x∈X, ∀ y∈X, dist x y ≤ 1)
    (hw : WidthOne X) (hc : IsCompact X) (hv : Convex ℝ X)
    {z : ℂ} {ε : ℝ} (hε : 0≤ε) (hz : ∀ x∈X, dist z x ≤ 1+ε) :
    ∃ x∈X, dist z x ≤ ε := by
  obtain ⟨o,ho,_⟩ := hw 0
  obtain ⟨v,hv',hu⟩ := hc.exists_isMinOn ⟨o,ho⟩ (continuous_const.dist continuous_id).continuousOn
    (f:=fun x => dist z x)
  refine ⟨v,hv',?_⟩
  by_contra! hf
  let r := ‖z-v‖
  have hr : 0 < r := hε.trans_lt (by simpa only [r,dist_eq_norm] using hf)
  have hp : 0 < 1+r := by positivity
  let u := (r⁻¹ : ℝ) • (z-v)
  have h1 : ‖u‖=1 := by
    rw [show u = (r⁻¹ : ℝ) • (z-v) from rfl,PlaneDiameter.smul_norm,
      Real.norm_of_nonneg (by positivity)]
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
  rw [dist_eq_norm,dist_eq_norm,h₁,PlaneDiameter.smul_norm,
    Real.norm_of_nonneg (by positivity),← dist_eq_norm z y] at hl
  have h₂ : r ≤ r/(1+r)*(1+ε) := hl.trans (mul_le_mul_of_nonneg_left (hz y hy) (by positivity))
  have h₃ : r*(1+r) ≤ r*(1+ε) := by
    apply (le_div_iff₀ hp).mp
    simpa only [div_mul_eq_mul_div] using h₂
  have h₄ : 1+r ≤ 1+ε := (mul_le_mul_iff_right₀ hr).mp h₃
  have hrf : ε < r := by simpa only [r,dist_eq_norm] using hf
  linarith only [h₄,hrf]


lemma aligned_convex {X : Set ℂ} (hX : Convex ℝ X) (c : ℂ) (d : ℝ) :
    Convex ℝ (aligned c d '' X) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
  refine ⟨a • x + b • y,hX hx hy ha hb hab,?_⟩
  have he : (a:ℂ)+(b:ℂ)=1 := by exact_mod_cast hab
  simp only [aligned,Complex.real_smul]
  linear_combination turn d*c*he

lemma aligned_width {X : Set ℂ} (hX : WidthOne X) (c : ℂ) (d : ℝ) :
    WidthOne (aligned c d '' X) := by
  intro a
  obtain ⟨x,hx,y,hy,hxy⟩ := hX (a+d)
  refine ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,?_⟩
  rw [aligned,aligned,←mul_sub,←mul_assoc,←turn_add]
  convert hxy using 3
  ring

/-- Finch's Hausdorff stability consequence with the constant 6000.
Only the same finite comparison hypothesis as the main theorem is
required. -/
theorem width_one_hausdorff_stability {X : Set ℂ} (ht : Tests)
    (h : ∀ x∈X, ∀ y∈X, dist x y ≤ 1)
    (hw : WidthOne X) (hc : IsCompact X) (hv : Convex ℝ X) :
    ∃ c d, hausdorffDist (aligned c d '' X) reuleaux ≤
      6000*(price reuleaux-price X) := by
  obtain ⟨x,hx,_⟩ := hw 0
  have hn : X.Nonempty := ⟨x,hx⟩
  obtain ⟨c,d,θ,k,hθ,hk,hXY⟩ := fit hn h
  let Y := aligned c d '' X
  have fwd : ∀ z∈Y, ∃ y∈reuleaux, dist z y ≤ θ := by
    rintro _ ⟨x,hx,rfl⟩
    exact close_to_reference hk hθ (hXY x hx)
  have hY : ∀ x∈Y, ∀ y∈Y, dist x y ≤ 1 := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [aligned_isom]
    exact h x hx y hy
  have hCompact : IsCompact Y :=
    hc.image (Isometry.of_dist_eq (aligned_isom c d)).continuous
  have back : ∀ y∈reuleaux, ∃ z∈Y, dist y z ≤ θ := by
    intro y hy
    apply width_near hY (aligned_width hw c d) hCompact (aligned_convex hv c d) hθ.1
    intro z hz
    obtain ⟨w,hw,hz⟩ := fwd z hz
    have he := unit_diameter y hy w hw
    exact (dist_triangle y w z).trans (by rw [dist_comm w z]; linarith)
  have hr : ∀ x∈X, dist c x ≤ radius (beta θ) := by
    intro x hx
    rw [← aligned_norm]
    exact (hXY x hx).1
  have bound := supremum_le hn (global_angle ht reference h hr)
  rw [radius_back hθ] at bound
  exact ⟨c,d,(hausdorffDist_le_of_mem_dist hθ.1 fwd back).trans (by linarith)⟩

end PlaneDiameter.Hausdorff
