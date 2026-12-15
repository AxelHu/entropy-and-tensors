import PolygonStar.Bilinear
import PlanarStar.Tilt
/-! Three-point chart with the observer at label zero. -/
noncomputable section
namespace PolygonStar.Contact
open Real PlanarStar Finset
open Margins (real_sq)
set_option maxHeartbeats 1700000

def θ (β γ : ℝ) : Fin 3 → ℝ := ![0,2*γ,π+2*β]

structure Setup (p : Site) (β γ : ℝ) : Prop where
  inside : Inside (β/2) β γ
  rp : 0 < r.real p
  sp : 0 < s.real p
  by₁ : cy.real p = s.real p * cos β
  by₂ : sy.real p = s.real p * sin β
  bz₁ : cz.real p = r.real p * cos γ
  bz₂ : sz.real p = r.real p * sin γ

theorem setup_exists {β γ : ℝ} (hi : Inside (β/2) β γ) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ Setup (PolygonStar.site x y) β γ := by
  obtain ⟨ha,hb,hc,hg⟩ := hi.tan_chain
  let x := tan (β/2) / (1-tan (γ/2))
  let y := (tan (γ/2) - tan (β/2)) / (1-tan (γ/2))
  have hd := sub_pos.mpr hg
  have hx : 0 < x := div_pos (ha.trans hb) hd
  have hy : 0 < y := div_pos (sub_pos.mpr hc) hd
  have hp := direction_scale (hi.a0.trans hi.ab) (hi.bc.trans hi.cp)
      (show x = (1+x+y)*tan (β/2) by unfold x y; field_simp; ring)
  have hq := direction_scale ((hi.a0.trans hi.ab).trans hi.bc) hi.cp
      (show x+y = (1+x+y)*tan (γ/2) by unfold x y; field_simp; ring)
  refine ⟨x,y,hx,hy,hi,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [r,s,d,cy,sy,cz,sz,show (PolygonStar.site x y).u = x by rfl,
    show (PolygonStar.site x y).t = y by rfl,real_sq]
  · positivity
  · positivity
  · linear_combination hp.1
  · linear_combination hp.2
  · linear_combination hq.1
  · linear_combination hq.2

lemma G_diag (x : ℝ) : G x x = 563/1320 := by
  norm_num [G,PlanarStar.H,chord]

lemma G_symm (x y : ℝ) : G x y = G y x := by
  rw [G,G,chord_comm,show x-y = -(y-x) by ring,cos_neg]

namespace Setup
variable {p : Site} {β γ : ℝ} (S : Setup p β γ)
include S

lemma light (i j : Fin 3) (hne : i ≠ j) :
    0 < chord (θ β γ i) (θ β γ j) := by
  have he (i : Fin 3) : θ β γ i = angles (β/2) β γ i.succ := by
    fin_cases i <;> simp [θ,angles,half]
    ring
  rw [he, he]
  exact S.inside.light _ _ (by simpa using hne)

lemma first : e.real p = r.real p * chord 0 (2*γ) := by
  have hq := S.inside
  rcases hq with ⟨ha,hb,hc,hg⟩
  have hs := sin_pos_of_pos_of_lt_pi (by linarith : 0 < γ) (by linarith)
  rw [chord_comm,chord,sub_zero,show 2*γ /2 = γ by ring]
  simp [e,S.bz₂,abs_of_pos hs]
  ring

lemma second : f.real p = s.real p * chord 0 (π+2*β) := by
  have hq := S.inside
  rcases hq with ⟨ha,hb,hc,hg⟩
  have hc' := cos_pos_of_mem_Ioo (show β ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith,by linarith⟩)
  rw [chord_comm,chord,sub_zero,show (π+2*β)/2 = β+π/2 by ring,sin_add_pi_div_two]
  simp [f,S.by₁,abs_of_pos hc']
  ring

lemma paired : dot.real p = r.real p*s.real p*cos (γ-β) := by
  simp [dot,S.by₁,S.by₂,S.bz₁,S.bz₂,cos_sub]
  ring

lemma third : k.real p = r.real p*s.real p * chord (2*γ) (π+2*β) := by
  have hq := S.inside
  rcases hq with ⟨ha,hb,hc,hg⟩
  have hc' := cos_pos_of_mem_Ioo (show γ-β ∈ Set.Ioo (-(π/2)) (π/2) from ⟨by linarith,by linarith⟩)
  rw [chord_comm,chord,show (π+2*β-2*γ)/2 = -(γ-β)+π/2 by ring,sin_add_pi_div_two,cos_neg]
  simp [k,S.paired,abs_of_pos hc']
  ring

lemma total : h.real p = (r.real p)^2 * (s.real p)^2 * denom β γ := by
  simp [h,S.paired,S.bz₂,S.by₁,denom]
  ring

lemma hp : 0 < h.real p := by
  have hr := S.rp
  have hs := S.sp
  have hd := S.inside.den
  rw [S.total]; positivity

lemma weight₀ : o.real p = h.real p * masses β γ 0 := by
  have hd := S.inside.den
  simp [o,S.total,S.paired,S.by₁,S.by₂,S.bz₁,S.bz₂,masses,sin_sub]
  field_simp

lemma weight₁ : b.real p = h.real p * masses β γ 1/(r.real p)^2 := by
  have hd := S.inside.den
  have hr := S.rp
  simp [b,S.total,S.by₁,S.by₂,masses]
  field_simp

lemma weight₂ : w.real p = h.real p * masses β γ 2/(s.real p)^2 := by
  have hd := S.inside.den
  have hs := S.sp
  simp [w,S.total,S.bz₁,S.bz₂,masses]
  field_simp

end Setup
end PolygonStar.Contact
