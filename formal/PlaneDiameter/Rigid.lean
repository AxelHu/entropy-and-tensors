import PlaneDiameter.Spacings

/-! A least enclosing disk above the half-diameter reduces to one point of the parameter triangle. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

def aligned (c : ℂ) (d : ℝ) (z : ℂ) := turn d * (z-c)

lemma aligned_isom (c : ℂ) (d : ℝ) (x y : ℂ) :
    dist (aligned c d x) (aligned c d y) = dist x y := by
  rw [aligned,aligned,dist_eq_norm,← mul_sub,norm_mul,norm_turn,one_mul,← dist_eq_norm,dist_sub_right]

lemma aligned_norm (c : ℂ) (d : ℝ) (x : ℂ) : ‖aligned c d x‖ = dist c x := by
  rw [aligned,norm_mul,norm_turn,one_mul,← dist_eq_norm,dist_comm]

lemma align_contact {c x : ℂ} {k : Param} {θ a d : ℝ} {j : Fin 3}
    (he : c-x = spoke a (radius (beta θ))) (h : d+a=angle k θ j) :
    aligned c d x = opposite k θ j := by
  rw [aligned,← neg_sub,he,mul_neg,spoke_shift,h,opposite,radial,Complex.real_smul]
  rfl

lemma alignment {x : ι → ℂ} {c : ℂ} {r : ℝ}
    (hx : ∀ i j, dist (x i) (x j) ≤ 1)
    (hc : LeastDisk x c r) (hr : 1/2<r) :
    ∃ θ ∈ Set.Ico (0:ℝ) π, r=radius (beta θ) ∧
      ∃ k, Triangle k ∧ ∃ d, ∀ i, aligned c d (x i) ∈ body k θ := by
  let b := Real.arccos (1/(2*r))
  have hh : 0 < r := by linarith
  have hr1 : 1/(2*r)<1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hr0 : 0 < 1/(2*r) := by positivity
  have hb : 0 < b := Real.arccos_pos.mpr hr1
  have hb' : b < π/2 := Real.arccos_lt_pi_div_two.mpr hr0
  have hco : Real.cos b = 1/(2*r) := Real.cos_arccos (by linarith) hr1.le
  have he : 2*r*Real.cos b = 1 := by rw [hco]; field_simp
  obtain ⟨g,l,h,ht⟩ := tripod hx hc hh ⟨hb.le,hb'.le⟩ he
  obtain ⟨hpos,k,hk,h₁,h₂⟩ := spacings ht
  let θ := π - 6*b
  let d := angle k θ 0 - g - l
  have hθ : beta θ = b := by unfold beta θ; ring
  have hrad : r = radius (beta θ) := by
    rw [radius,hθ,hco]
    field_simp
  have hw (j : Fin 3) : ∃ u, aligned c d (x u) = opposite k θ j := by
    fin_cases j
    · obtain ⟨u,hu⟩ := ht.low
      exact ⟨u,align_contact (j:=0) (hrad ▸ hu) (by unfold d; ring)⟩
    · obtain ⟨u,hu⟩ := ht.mid
      exact ⟨u,align_contact (j:=1) (hrad ▸ hu) (by unfold d θ; linarith)⟩
    · obtain ⟨u,hu⟩ := ht.high
      exact ⟨u,align_contact (j:=2) (hrad ▸ hu) (by unfold d θ; linarith)⟩
  refine ⟨θ,⟨hpos,by unfold θ; linarith⟩,hrad,k,hk,d,fun i => ⟨?_,fun j => ?_⟩⟩
  · rw [aligned_norm,←hrad]
    exact hc.mem i
  · obtain ⟨u,hu⟩ := hw j
    rw [←hu,aligned_isom]
    exact hx i u
