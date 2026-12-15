import PlanarStar.Estimate
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.InnerProductSpace.PiL2

open Real Finset
open scoped RealInnerProductSpace
noncomputable section
namespace PlanarStar
set_option maxHeartbeats 950000

abbrev Plane := EuclideanSpace ℝ (Fin 2)
def arrow (t : ℝ) : Plane := WithLp.toLp 2 (ray t)

lemma coords (x y : Plane) : ⟪x,y⟫ = x 0*y 0 + x 1*y 1 := by
  simpa [dotProduct,Fin.sum_univ_succ,mul_comm] using EuclideanSpace.inner_eq_star_dotProduct x y

lemma inner_arrow (u v : ℝ) : ⟪arrow u,arrow v⟫ = cos (u-v) := by
  simp [coords,arrow,ray,cos_sub]

lemma norm_arrow (u : ℝ) : ‖arrow u‖ = 1 := by
  have h := inner_arrow u u
  rw [real_inner_self_eq_norm_sq,sub_self,cos_zero] at h
  nlinarith [norm_nonneg (arrow u)]

lemma dist_arrow (u v : ℝ) : ‖arrow u - arrow v‖ = chord u v := by
  apply (sq_eq_sq₀ (norm_nonneg _) (chord_bounds _ _).1).mp
  rw [norm_sub_sq_real,norm_arrow,norm_arrow,inner_arrow,chord_sq]
  ring

lemma angle_rep (v : Plane) : ∃ t, ‖v‖ • arrow t = v := by
  let x : ℂ := ⟨v 0,v 1⟩
  have hx : ‖v‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [←real_inner_self_eq_norm_sq,coords,Complex.sq_norm,Complex.normSq_apply]
  refine ⟨x.arg,?_⟩
  rw [hx]
  apply PiLp.ext;intro i;fin_cases i
  · exact Complex.norm_mul_cos_arg x
  · exact Complex.norm_mul_sin_arg x

lemma chord_bound (u v f g : ℝ) (h : chord u v = 0 → f=g) :
    ‖(amp f)^2 • arrow u - (amp g)^2 • arrow v‖ ≤ bound (chord u v) f g := by
  let l := chord u v
  rcases eq_or_lt_of_le (chord_bounds u v).1 with he|he
  · rw [h he.symm,show arrow u = arrow v from sub_eq_zero.mp
      (norm_eq_zero.mp ((dist_arrow u v).trans he.symm)),sub_self,norm_zero,← he]
    simp [bound]
  have hl : 0 < l := he
  have hb : l ≤ 2 := (chord_bounds _ _).2
  have hc : l^2=2-2*cos (u-v) := chord_sq _ _
  let W := ‖(amp f)^2 • arrow u - (amp g)^2 • arrow v‖
  have hn : W^2 = (amp f)^4+(amp g)^4-2*(amp f)^2*(amp g)^2*cos (u-v) := by
    unfold W
    rw [norm_sub_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
        norm_arrow,norm_arrow,inner_arrow,Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg (sq_nonneg _)]
    ring
  have eq : bound l f g*l = amp f*amp g*l^2+2*(amp f-amp g)^2 := by
    unfold bound
    rw [add_mul,div_mul_cancel₀ _ hl.ne']
    ring
  have hp : 0 ≤ bound l f g*l := by
    rw [eq]
    have hp' : 0 ≤ 2-l^2/4 := by nlinarith
    nlinarith [mul_nonneg hp' (sq_nonneg (amp f - amp g)),
      mul_nonneg (sq_nonneg l) (sq_nonneg (amp f + amp g))]
  have hh : 0 ≤ 4-l^2 := by nlinarith
  have hm : (W*l)^2 ≤ (bound l f g*l)^2 := by
    rw [eq,mul_pow,hn]
    linear_combination (amp f-amp g)^4 * hh - (amp f)^2*(amp g)^2*l^2*hc
  exact le_of_mul_le_mul_right ((sq_le_sq₀ (mul_nonneg (norm_nonneg _) hl.le) hp).mp hm) hl

end PlanarStar
