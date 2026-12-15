import PolygonStar.ContactRows

/-! Undo the positive multiplier on the contact face. -/
noncomputable section
namespace PolygonStar.Contact
open Real Finset PlanarStar
open PlanarStar.Panel (Vec)
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def addend (l k H F y : ℝ) :=
  -(443/13200)*H^2-2*(l/5+k/10)*H*F+2*H*y/3-4/5*((H-F)^2/l)

lemma addend_eq (h b r e k H F y : ℝ) (hr : 0 < r) (he : 0 < e) :
    feeExtra (h*b/r^2) r (r*e) (1320*r^2*k) (1320*r^2*H)
      (1320*r^2*H-r^2*(1320*F)) (r^2*y) (1320*F) =
    r^2*(r*e)*h*b*13200*1320^2*addend e k H F y := by
  unfold feeExtra addend
  field_simp
  ring

def residual (o b w l j k q D Z F H L x y z : ℝ) :=
  o*bill D Z 0 (563/1320) F F x x +
    b*bill D Z l k H F y x + w*bill D Z j q L F z x - 7/10*o*(D+Z)

lemma bridge (h r s o b w l j k q D Z F H L x y z : ℝ)
    (h₁ : o+b+w=1) (hr : 0 < r) (hs : 0 < s) (hl : 0 < l) (hj : 0 < j) :
    (1320*(13200*h*aux (b*l+w*j) o)*(1320*D)
      +1320^2*(13200*h*sec (b*l+w*j) o)*Z
      +(6037*h-1569*(h*o))*(1320*F)^2
      +2200*1320*(h+2*(h*o))*(2*(1320*F)*x))*r^2*s^2*(r*l)*(s*j)
      +s^2*(s*j)*feeExtra (h*b/r^2) r (r*l) (1320*r^2*k)
        (1320*r^2*H) (1320*r^2*H-r^2*(1320*F)) (r^2*y) (1320*F)
      +r^2*(r*l)*feeExtra (h*w/s^2) s (s*j) (1320*s^2*q)
        (1320*s^2*L) (1320*s^2*L-s^2*(1320*F)) (s^2*z) (1320*F) =
     (13200*h*1320^2*r^2*s^2*(r*l)*(s*j))*residual o b w l j k q D Z F H L x y z := by
  rw [addend_eq _ _ _ _ _ _ _ _ hr hl,addend_eq _ _ _ _ _ _ _ _ hs hj]
  rw [show w=1-o-b by linarith]
  unfold aux sec residual addend bill
  simp only [div_zero]
  ring

namespace Setup
variable {p : Site} {β γ : ℝ} (S : Setup p β γ) (c : Vec 3) (z : Vec 2)
include S

lemma mass : masses β γ 0 + masses β γ 1 + masses β γ 2 = 1 := by
  rw [add_assoc]
  simpa [Fin.sum_univ_succ] using mass_one S.inside.den.ne'

lemma contact_score :
    score p (vector p c z) coeff =
      (13200*h.real p*1320^2*(r.real p)^2*(s.real p)^2*
        (r.real p*chord 0 (2*γ))*(s.real p*chord 0 (π+2*β))) *
      residual (masses β γ 0) (masses β γ 1) (masses β γ 2)
        (chord 0 (2*γ)) (chord 0 (π+2*β)) (G 0 (2*γ)) (G 0 (π+2*β))
        (gram G (θ β γ) c) (normSq z)
        (point β γ c z 0) (point β γ c z 1) (point β γ c z 2)
        (PlanarStar.dot z 0) (PlanarStar.dot z (2*γ)) (PlanarStar.dot z (π+2*β)) := by
  rw [evaluate,S.first_allowance,S.second_allowance,S.weight₀,S.weight₁,S.weight₂,
    S.first,S.second,S.kern₁,S.kern₂,S.rowF,S.rowH,S.rowL,rowX,S.rowY,S.rowZ,quadratic,S.main_eq]
  rw [show vector p c z 3 = z 0 from rfl,show vector p c z 4 = z 1 from rfl,← normSq_eq]
  exact bridge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S.mass S.rp S.sp
    (S.light 0 1 (by decide)) (S.light 0 2 (by decide))

lemma refund (hscore : 0 ≤ score p (vector p c z) coeff) :
    7/10*masses β γ 0*(gram G (θ β γ) c + normSq z) ≤
    ∑ i : Fin 3, masses β γ i * bill (gram G (θ β γ) c) (normSq z)
      (chord 0 (θ β γ i)) (G 0 (θ β γ i)) (point β γ c z i) (point β γ c z 0)
      (PlanarStar.dot z (θ β γ i)) (PlanarStar.dot z 0) := by
  have hl : 0 < chord 0 (2*γ) := S.light 0 1 (by decide)
  have hj : 0 < chord 0 (π+2*β) := S.light 0 2 (by decide)
  have hr := S.rp
  have hs := S.sp
  have hh := S.hp
  rw [S.contact_score] at hscore
  have hp := nonneg_of_mul_nonneg_right hscore (by positivity)
  unfold residual at hp
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,← add_assoc]
  rw [show (0:Fin 2).succ = (1:Fin 3) from rfl,
    show (0:Fin 1).succ.succ = (2:Fin 3) from rfl,
    show θ β γ 0 = 0 from rfl, show θ β γ 1 = 2*γ from rfl,
    show θ β γ 2 = π+2*β from rfl,show chord 0 0 = 0 by simp [chord],G_diag]
  exact sub_nonneg.mp hp

end Setup
end PolygonStar.Contact
