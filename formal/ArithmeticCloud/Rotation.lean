import ArithmeticCloud.Axis

/-! A check of the two displayed matrices, including their scale, and two observables for actual rotations. -/
open Finset
namespace ArithmeticCloud
set_option maxHeartbeats 1200000


abbrev Vec := ℤ × ℤ × ℤ
def unitI : Vec := (1,0,0)
def unitJ : Vec := (0,1,0)
def unitK : Vec := (0,0,1)

def distSq (x y : Vec) : ℤ :=
  3*(x.1-y.1)^2 + 5*(x.2.1-y.2.1)^2 + 15*(x.2.2-y.2.2)^2

def coeff (a : Bool) : ℤ := if a then -1 else 1

/-- Matrix of the letter, multiplied by 6. -/
def matrix (a : Bool) (v : Vec) : Vec :=
  let (x,y,z) := v
  let s := coeff a
  (-4*x+10*z, 3*s*x+3*y+6*s*z, -x+3*s*y-2*z)

def rot (w : List Bool) (v : Vec) := w.foldr matrix v

theorem matrix_isometry (a : Bool) (x y : Vec) :
    distSq (matrix a x) (matrix a y) = 36*distSq x y := by
  cases a <;> simp [matrix, coeff, distSq] <;> ring

theorem rotation_isometry (w : List Bool) (x y : Vec) :
    distSq (rot w x) (rot w y) = 36^w.length*distSq x y := by
  induction w with
  | nil => simp [rot]
  | cons a w h =>
    change distSq (matrix a (rot w x)) (matrix a (rot w y)) = _
    rw [matrix_isometry, h, List.length_cons, pow_succ',mul_assoc]

def timesVec (k : ℤ) (v : Vec) : Vec := (k*v.1,k*v.2.1,k*v.2.2)

theorem timesVec_mul (k l : ℤ) (x : Vec) : timesVec (k*l) x = timesVec k (timesVec l x) := by
  ext <;> dsimp [timesVec] <;> ring

theorem matrix_timesVec (a : Bool) (k : ℤ) (v : Vec) :
    matrix a (timesVec k v) = timesVec k (matrix a v) := by
  ext <;> dsimp [matrix, timesVec] <;> ring

theorem dist_timesVec (k : ℤ) (v w : Vec) :
    distSq (timesVec k v) (timesVec k w) = k^2 * distSq v w := by
  dsimp [distSq, timesVec]; ring

namespace Q

def axisJ : Q := ⟨-1,0,-1,-2⟩
def axisK : Q := ⟨-1,-2,3,0⟩
def coords (q : Q) : Vec := (h₁ q,h₂ q,h₃ q)

theorem matrix_gen (a : Bool) (x : Q) :
    matrix a (coords x) = timesVec 3 (coords (gen a * x * bar (gen a))) := by
  cases a <;> ext <;> simp [matrix,coeff,coords,h₁,h₂,h₃,gen,bar,mul_def,times,timesVec] <;> ring

theorem rot_coords (w : List Bool) (x : Q) :
    rot w (coords x) = timesVec (3^w.length) (coords (val w * x * bar (val w))) := by
  induction w with
  | nil =>
    have h : bar 1 = 1 := by decide
    simp [rot,val,h,timesVec]
  | cons a w h =>
    change matrix a (rot w (coords x)) = _
    rw [h,matrix_timesVec,matrix_gen,← timesVec_mul,List.length_cons,pow_succ,val,bar_mul]
    simp only [assoc]

def moved (p q x : Q) := distSq (coords (p*x*bar p)) (coords (q*x*bar q))

theorem moved_rot {n : ℕ} {u v : List Bool} (hu : u.length = n) (hv : v.length = n)
    {x : Q} {w : Vec} (hw : coords x = timesVec 6 w) :
    36 * distSq (rot u w) (rot v w) = (9:ℤ)^n * moved (val u) (val v) x := by
  have h (l : List Bool) (k : ℤ) (z : Vec) : rot l (timesVec k z) = timesVec k (rot l z) := by
    induction l with
    | nil => rfl
    | cons a l ih => exact (congrArg (matrix a) ih).trans (matrix_timesVec a k _)
  have e : (9:ℤ)^n = (3^n)^2 := by rw [← pow_mul,mul_comm n 2,pow_mul];rfl
  rw [show (36:ℤ)=6^2 by decide]
  rw [e,moved,← dist_timesVec,← dist_timesVec,← h,← h,← hw,rot_coords,rot_coords,hu,hv]

theorem moved_axis (p q : Q) : moved p q axis = gap p q := rfl

set_option maxHeartbeats 3000000 in
theorem moved_j (p q : Q) :
    moved p q axisJ = 180*(N p-N q)^2 + 20*(3*h₁ (bar p*q)^2 + 15*h₃ (bar p*q)^2) := by
  dsimp [moved,distSq,coords,h₁,h₂,h₃,mul_def,times,bar,axisJ,N]; ring

set_option maxHeartbeats 3000000 in
theorem moved_k (p q : Q) :
    moved p q axisK = 540*(N p-N q)^2 + 60*(3*h₁ (bar p*q)^2 + 5*h₂ (bar p*q)^2) := by
  dsimp [moved,distSq,coords,h₁,h₂,h₃,mul_def,times,bar,axisK,N]; ring

end Q

end ArithmeticCloud
