import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The lift, left translations, logarithmic coordinates, and simultaneous insertion. -/
noncomputable section
namespace TriangularRates
open Finset
open scoped Classical

@[ext] structure G where
  x : ℝ
  t : ℝ
  y : ℝ

namespace G

def mul (v w : G) : G := ⟨v.x+w.x,v.t+w.t,v.y+w.y+v.t*w.x⟩
def inv (v : G) : G := ⟨-v.x,-v.t,-v.y+v.t*v.x⟩

instance : Group G where
  mul := mul
  one := ⟨0,0,0⟩
  inv := inv
  mul_assoc u v w := by change mul (mul u v) w = mul u (mul v w); ext <;> simp [mul] <;> ring
  one_mul v := by change mul ⟨0,0,0⟩ v = v; ext <;> simp [mul]
  mul_one v := by change mul v ⟨0,0,0⟩ = v; ext <;> simp [mul]
  inv_mul_cancel v := by
    change mul (inv v) v = ⟨0,0,0⟩
    ext <;> simp [mul,inv]

@[simp] theorem x_mul (v w : G) : (v*w).x = v.x+w.x := rfl
@[simp] theorem t_mul (v w : G) : (v*w).t = v.t+w.t := rfl
@[simp] theorem y_mul (v w : G) : (v*w).y = v.y+w.y+v.t*w.x := rfl
@[simp] theorem x_one : (1 : G).x = 0 := rfl
@[simp] theorem t_one : (1 : G).t = 0 := rfl
@[simp] theorem y_one : (1 : G).y = 0 := rfl
@[simp] theorem x_inv (v : G) : v⁻¹.x = -v.x := rfl
@[simp] theorem t_inv (v : G) : v⁻¹.t = -v.t := rfl
@[simp] theorem y_inv (v : G) : v⁻¹.y = -v.y+v.t*v.x := rfl

def scale (a d : ℝ) (v : G) : G := ⟨a*v.x,d*v.t,(a*d)*v.y⟩

theorem scale_mul (a d : ℝ) (v w : G) :
    scale a d (v*w) = scale a d v * scale a d w := by
  ext <;> simp [scale] <;> ring

theorem scale_inv (a d : ℝ) (v : G) :
    scale a d v⁻¹ = (scale a d v)⁻¹ := by
  ext <;> simp [scale]; ring

theorem scale_comp (a b c d : ℝ) (v : G) :
    scale a b (scale c d v) = scale (a*c) (b*d) v := by
  ext <;> simp [scale] <;> ring

def plane (v : G) : ℝ × ℝ := (v.x,v.y)

theorem lift (a b c u v : ℝ) (ha : a ≠ 0) (w : G) :
    plane (⟨u,c/a,v⟩ * scale a (b/a) w) =
     (a*w.x+u,b*w.y+c*w.x+v) := by
  ext <;> simp [plane,scale] <;> field_simp <;> ring

def z (v : G) : ℝ := v.y-v.x*v.t/2
def exp (x t z : ℝ) : G := ⟨x,t,z+x*t/2⟩

@[simp] theorem exp_z (v : G) : exp v.x v.t v.z = v := by
  ext <;> simp [exp,z]

@[simp] theorem z_exp (x t z : ℝ) : (exp x t z).z = z := by
  simp [exp,G.z]

theorem z_mul (v w : G) :
    (v*w).z = v.z+w.z+(v.t*w.x-v.x*w.t)/2 := by
  simp [z]; ring

def transport (s e : G) : G := s⁻¹*e*s

theorem through (s : G) (x t z ξ τ ω : ℝ) :
    transport s ((exp x t z)⁻¹*exp (x+ξ) (t+τ) (z+2*ω)) =
     ⟨ξ,τ,2*ω+(x/2+s.x)*τ-(t/2+s.t)*ξ+ξ*τ/2⟩ := by
  ext <;> simp [transport,exp]; ring

def reference (l : List (G × G)) := (l.map Prod.fst).prod
def changed (l : List (G × G)) := (l.map fun p => p.1*p.2).prod
def corrections : List (G × G) → List G
  | [] => []
  | p :: l => transport (reference l) p.2 :: corrections l

theorem simultaneous (l : List (G × G)) :
    changed l = reference l * (corrections l).prod := by
  induction l with
  | nil => simp [reference,changed,corrections]
  | cons p l ih =>
    have hc : changed (p::l) = (p.1*p.2)*changed l := by simp [changed]
    have hr : reference (p::l) = p.1*reference l := by simp [reference]
    rw [hc,hr,ih,corrections,List.prod_cons]
    simp only [transport, mul_assoc, mul_inv_cancel_left]

end G

end TriangularRates
