import PlanarStar.Mean

/-! The test is the square of an affine perturbation of unit radius.
All divisions by a zero chord are zero. -/
open Real Finset
noncomputable section
namespace PlanarStar
open Panel
set_option maxHeartbeats 900000
variable {ι : Type} [Fintype ι]

def amp (f : ℝ) := (1-2/5*f)
def bound (l f g : ℝ) := l * amp f * amp g + 2*(amp f-amp g)^2/l
def account (D Z U l : ℝ) :=
  5/2*(l-C) + (L-5/8-(2/3)*(l-L))*D + (1-(l-L)/2)*Z + (5/8)*U

lemma estimator (D Z U l k f g p q u v : ℝ)
    (hu : 0 ≤ U+(4/5)*(f*p+g*q)+(4/25)*((f^2+g^2)*(H-28/33)+2*f*g*k)) :
    (5/2)*(bound l f g - C * (amp f)^2) + bill D Z l k f g u v +
      (l*(f+g)-((C+(p-f)/2+(2/3)*u)*f+(C+(q+g+(2/3)*v)/2)*g)) ≤
    account D Z U l + C*(f-g) := by
  rw [bill_eq]
  unfold account bound amp
  have he := mul_nonneg (sub_nonneg.mpr L_lt_C.le) (sq_nonneg f)
  linear_combination (5/8)*hu + (2/5)*he

namespace Plan
variable (P : Plan ι)
lemma young (i j : ι) :
    0 ≤ P.U+(4/5)*(P.f i*P.p i+P.f j*P.p j)+(4/25)*
      (((P.f i)^2+(P.f j)^2)*(H-28/33)+2*P.f i*P.f j*G (P.x j) (P.x i)) := by
  let x := ![P.x i,P.x j]
  let b := ![-2/5*P.f i,-2/5*P.f j]
  have h := le_trans (joint_K P.x P.b x b) (add_le_add (le_refl _) (gram_K_le_G x b))
  have he (u) : G u u = H-28/33 := by simp [G]
  rw [show gram K P.x P.b=P.U from rfl] at h
  unfold x b at h
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,gram,
    Matrix.cons_val_zero,Matrix.cons_val_succ,he,G_comm (P.x i) (P.x j)] at h
  unfold p
  linarith

def strip (i j : ι) := P.l i j*(P.f i+P.f j)-(P.n i*P.f i+P.m j*P.f j)

lemma estimate (i j : ι) :
    (5/2)*(bound (P.l i j) (P.f i) (P.f j) - C * (amp (P.f i))^2) +
      test P.x P.a P.z (P.x i) (P.x j) + P.strip i j ≤
      account P.D P.Z P.U (P.l i j) + C*(P.f i-P.f j) := by
  rw [test,fee,chord_comm (P.x j),strip,P.m_eq,P.n_eq]
  exact estimator _ _ _ _ _ _ _ _ _ _ _ (P.young i j)

lemma mean_account :
    P.mean (fun i j => account P.D P.Z P.U (P.l i j)) = account P.D P.Z P.U P.M := by
  have he (l : ℝ) : account P.D P.Z P.U l =
      (5/2-2/3*P.D-P.Z/2)*l+account P.D P.Z P.U 0 := by unfold account;ring
  conv_lhs =>
    arg 2
    ext i j
    rw [he]
  rw [mean_add,mean_mul,mean_l,mean_const,← he]

lemma no_plan (h : C < P.M)
    (hh : C * (∑ i, P.μ i*(amp (P.f i))^2) ≤
      P.mean (fun i j => bound (P.l i j) (P.f i) (P.f j))) : False := by
  have h₁ : P.mean P.strip = 0 := by
    unfold strip;rw [mean_sub,mean_strip,sub_self]
  have he := P.mean_mono P.estimate
  rw [mean_add,mean_add,mean_mul,mean_sub,mean_mul,mean_left,h₁,
    mean_add,mean_account,mean_tilt] at he
  have hm : 0 < P.D := by linarith [P.mass_gap,P.U0]
  have hl := sub_pos.mpr L_lt_C
  have hd := sub_pos.mpr (L_lt_C.trans h)
  unfold account at he
  linarith [P.mean_coupon,P.mass_gap,mul_pos hl hm,mul_pos hd hm,
    mul_nonneg hd.le P.Z0]

end Plan
end PlanarStar
