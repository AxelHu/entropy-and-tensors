import PlanarStar.Penalty

/-! A positive finite-support gap of the same order as that of regular polygons. -/
open Real Finset
noncomputable section
namespace PlanarStar
set_option maxHeartbeats 1200000
variable {ι : Type} [Fintype ι]

def deficit (m : ι → ℝ) := concentration m^2/20000
def penalized (m : ι → ℝ) := C - deficit m

lemma deficit_nonneg (m : ι → ℝ) : 0 ≤ deficit m := by unfold deficit; positivity

lemma penalized_large {m : ι → ℝ} (hp : ∀ i,0 ≤ m i) (ht : ∑ i,m i=1) :
    L < penalized m := by
  have hp' : 0 ≤ concentration m := sum_nonneg fun _ _ => sq_nonneg _
  have h := pow_le_pow_left₀ hp' (concentration_le hp ht) 2
  unfold penalized deficit
  linarith [L_gap]

namespace Plan
variable (P : Plan ι)

lemma no_gain (h : penalized P.μ < P.M)
    (hh : penalized P.μ * (∑ i, P.μ i*(amp (P.f i))^2) ≤
      P.mean (fun i j => bound (P.l i j) (P.f i) (P.f j))) : False := by
  have h₁ : P.mean P.strip = 0 := by
    unfold strip;rw [mean_sub,mean_strip,sub_self]
  have he := P.mean_mono P.estimate
  rw [mean_add,mean_add,mean_mul,mean_sub,mean_mul,mean_left,h₁,
    mean_add,mean_account,mean_tilt] at he
  have hM := (penalized_large P.pm P.tm).trans h
  have hx : 0 ≤ P.D-2*(P.M-C) := by linarith [P.mass_gap,P.D0,P.U0]
  have ht := mul_le_mul_of_nonneg_right C_lt_H.le hx
  unfold H at ht
  have hd : (39/50)*(concentration P.μ)^2 ≤ P.D-2*(P.M-C) := by
    linarith only [P.D_lower,ht,hx]
  have ha := mul_le_mul_of_nonneg_left P.total_amp (deficit_nonneg P.μ)
  unfold account at he
  unfold penalized deficit at h hh
  unfold deficit at ha
  linarith only [h,hd,ha,he,hh,P.mean_coupon,P.mass_gap,
    mul_le_mul_of_nonneg_right L_gap P.D0,
    mul_nonneg (sub_nonneg.mpr hM.le) P.Z0,mul_nonneg (sub_nonneg.mpr hM.le) P.D0,
    sq_nonneg (concentration P.μ)]

end Plan
end PlanarStar
