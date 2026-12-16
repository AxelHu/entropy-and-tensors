import ArithmeticCloud.Rotation
import ArithmeticCloud.Angle

/-! Direct matrix tests, with only integer arithmetic. -/
open Finset
namespace ArithmeticCloud
set_option maxHeartbeats 1200000


open Q

/-- 36^n times the ordinary squared weighted distance at i. -/
def axisTest (u v : List Bool) := distSq (rot u unitI) (rot v unitI)

/-- 120 · 36^n times the squared sine of the half-angle.
The factor 120 is 15 times the Frobenius-square to half-angle conversion 8. -/
def angleTest (u v : List Bool) := 5*axisTest u v +
  3*distSq (rot u unitJ) (rot v unitJ) + distSq (rot u unitK) (rot v unitK)

theorem axis_link {n : ℕ} {u v : List Bool} (hu : u.length = n) (hv : v.length = n) :
    36 * axisTest u v = (9:ℤ)^n * gap (val u) (val v) :=
  moved_rot hu hv (x:=axis) (w:=unitI) (by decide)

theorem total_movement (n : ℕ) {p q : Q} (hp : N p = 2^n) (hq : N q = 2^n) :
    5*gap p q + 3*moved p q axisJ + moved p q axisK = 120*angular n p q := by
  rw [gap_equal _ _ (hp.trans hq.symm), moved_j,moved_k,hp,hq,sub_self,angular]
  have h := ellipsoid (bar p * q)
  rw [N_mul,N_bar,hp,hq,← mul_pow,show (2:ℤ)*2 = 4 by decide] at h
  linarith

theorem angle_link {n : ℕ} {u v : List Bool} (hu : u.length = n) (hv : v.length = n) :
    36 * angleTest u v = 120 * (9:ℤ)^n * angular n (val u) (val v) := by
  have h := total_movement n (p:=val u) (q:=val v) (by rw [val_norm, hu]) (by rw [val_norm, hv])
  unfold angleTest
  linarith [axis_link hu hv, moved_rot hu hv (x:=axisJ) (w:=unitJ) (by decide),
    moved_rot hu hv (x:=axisK) (w:=unitK) (by decide), congrArg (fun x => 9^n*x) h]

theorem axis_num {n r B : ℕ} {u v : List Bool} (hu : u.length = n) (hv : v.length = n) :
    axisTest u v*r ≤ (B:ℤ)*36^n ↔ near n r (36*B) (val u,val v) := by
  rw [near,Nat.cast_mul,Nat.cast_ofNat]
  change _ ↔ gap (val u) (val v) * (r:ℤ) ≤ _
  rw [← mul_le_mul_iff_right₀ (by decide : (0:ℤ)<36), ← mul_assoc, axis_link hu hv,
    show (36:ℤ)^n = 9^n * 4^n by rw [← mul_pow];rfl]
  conv_lhs =>
    rhs
    rw [show (36:ℤ)*((B:ℤ)*(9^n*4^n)) = 9^n * (36*B*4^n) by ring]
  rw [mul_assoc, mul_le_mul_iff_right₀ (pow_pos (by decide : (0:ℤ) < 9) n)]

theorem angle_num {n r B : ℕ} {u v : List Bool} (hu : u.length = n) (hv : v.length = n) :
    angleTest u v*r ≤ 120*(B:ℤ)*36^n ↔ nearAngle n r (36*B) (val u,val v) := by
  rw [nearAngle,Nat.cast_mul,Nat.cast_ofNat]
  change _ ↔ angular n (val u) (val v) * (r:ℤ) ≤ _
  rw [← mul_le_mul_iff_right₀ (by decide : (0:ℤ)<36), ← mul_assoc, angle_link hu hv,
    show (36:ℤ)^n = 9^n * 4^n by rw [← mul_pow];rfl]
  conv_lhs =>
    rhs
    rw [show (36:ℤ)*(120*(B:ℤ)*(9^n*4^n)) = 120*9^n * (36*B*4^n) by ring]
  rw [mul_assoc (120*9^n), mul_le_mul_iff_right₀ (mul_pos (by decide : (0:ℤ) < 120)
    (pow_pos (by decide : (0:ℤ) < 9) n))]

end ArithmeticCloud
