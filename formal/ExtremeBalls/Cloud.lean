import ExtremeBalls.Scale
import ExtremeBalls.Fan

/-! All surviving anchors and their private cloud lie on a common sphere. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical RealInnerProductSpace

variable {V : Type} [DecidableEq V] [Fintype V] {n : ℕ}

namespace Scale
variable (s : Scale n) {I J : Finset V} {i : V}

def centre (I : Finset V) : Space V := s.c • ray I

def point (I : Finset V) (j : Fan I) : Space V :=
  (-s.a) • ray I + (s.a/2) • tip I j

lemma centre_sq (hi : #I=n) : ⟪s.centre I,s.centre I⟫ = n*s.c^2 := by
  rw [centre,real_inner_smul_left,real_inner_smul_right,ray_pair,hi]
  ring

lemma anchor (hi : #I=n) (h : i ∈ I) : dist (axis i) (s.centre I)^2 = s.rho := by
  rw [sq_dist,axis_pair,if_pos rfl,s.centre_sq hi,centre,real_inner_smul_right,
    axis_ray,if_pos h,mul_one]
  rfl

lemma larger (hi : #I=n+1) (h : i ∈ I) :
    s.rho < dist (axis i) (s.centre I)^2 := by
  rw [sq_dist,axis_pair,if_pos rfl,centre,real_inner_smul_right,real_inner_smul_left,
    real_inner_smul_right,ray_pair,hi,axis_ray,if_pos h,Nat.cast_add,Nat.cast_one,rho]
  nlinarith [sq_pos_of_pos s.cp]

lemma point_sq (hi : #I=n) (hc : Iᶜ.Nonempty) (j : Fan I) :
    ⟪s.point I j,s.point I j⟫ = n*s.a^2+(s.a/2)^2 := by
  simp only [point,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,tip_norm hc,tip_ray,ray_tip,ray_pair,hi]
  ring

lemma on_cloud (hi : #I=n) (hc : Iᶜ.Nonempty) (j : Fan I) :
    dist (s.point I j) (s.centre I)^2 = s.rho := by
  rw [sq_dist,s.point_sq hi hc,s.centre_sq hi,rho,← s.eq,point,centre,real_inner_smul_right,
    inner_add_left,real_inner_smul_left,real_inner_smul_left,ray_pair,tip_ray,hi]
  ring

lemma toward_axis (I : Finset V) (i : V) (u : Space V) :
    ⟪axis i-s.centre I,u⟫ = ⟪axis i,u⟫-s.c*⟪ray I,u⟫ := by
  rw [centre,inner_sub_left,real_inner_smul_left]

lemma toward_cloud (I : Finset V) (j : Fan I) (u : Space V) :
    ⟪s.point I j-s.centre I,u⟫ =
      (s.a/2)*⟪tip I j,u⟫-(s.a+s.c)*⟪ray I,u⟫ := by
  simp only [point,centre,inner_sub_left,inner_add_left,real_inner_smul_left]
  ring

end Scale

end ExtremeBalls
