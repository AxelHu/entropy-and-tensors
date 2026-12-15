import PlanarStar.Expansion
import PlanarStar.Condense
import Mathlib.Algebra.BigOperators.Fin

/-! Row and column potentials bound both the degree box and total
unsigned coefficient sum of the determinant. -/
namespace PlanarStar
open Finset
set_option maxHeartbeats 1300000
set_option maxRecDepth 8000

namespace Poly

def mass : Poly → ℕ
  | .u | .v | .t => 1
  | .c k => k
  | .add x y | .sub x y => x.mass + y.mass
  | .mul x y => x.mass * y.mass

def cap : Poly → Cap
  | .u => (1,0,0)
  | .v => (0,1,0)
  | .t => (0,0,1)
  | .c _ => 0
  | .add x y | .sub x y => x.cap ⊔ y.cap
  | .mul x y => x.cap + y.cap

noncomputable def real (p : Site) : Poly → ℝ
  | .u => p.u
  | .v => p.v
  | .t => p.t
  | .c k => k
  | .add x y => x.real p + y.real p
  | .sub x y => x.real p - y.real p
  | .mul x y => x.real p * y.real p

lemma expands (p : Site) (q : Poly) :
    Expand p q.mass q.cap (q.val p.b (p.b^47) (p.b^1645)) (q.real p) := by
  induction q with
  | c n => exact Expand.const _ _
  | u =>
    simpa [Mon.deg,Mon.num,Mon.pack,Mon.atR,real,mass,cap,val] using
      Expand.atom p ⟨1,1,0,0⟩ rfl
  | v =>
    simpa [Mon.deg,Mon.num,Mon.pack,Mon.atR,real,mass,cap,val] using
      Expand.atom p ⟨1,0,1,0⟩ rfl
  | t =>
    simpa [Mon.deg,Mon.num,Mon.pack,Mon.atR,real,mass,cap,val] using
      Expand.atom p ⟨1,0,0,1⟩ rfl
  | add x y hx hy => exact hx.add hy
  | sub x y hx hy =>
    simpa only [sub_eq_add_neg, real, mass, cap, val] using hx.add hy.neg
  | mul x y hx hy => exact hx.mul hy

@[simp] lemma real_add (p : Site) (x y : Poly) :
    real p (x+y) = real p x + real p y := rfl
@[simp] lemma real_sub (p : Site) (x y : Poly) :
    real p (x-y) = real p x - real p y := rfl
@[simp] lemma real_mul (p : Site) (x y : Poly) :
    real p (x*y) = real p x * real p y := rfl
@[simp] lemma real_nat (p : Site) (k : ℕ) :
    real p (OfNat.ofNat k) = k := rfl
end Poly

def rows : ℕ → ℕ × Cap
  | 0 => (35,6,0,10)
  | 1 => (27,2,0,6)
  | 2 => (38,2,4,10)
  | 3 => (33,2,0,10)
  | 4 => (25,4,0,8)
  | 5 => (26,4,0,8)
  | 6 => (32,4,0,8)
  | 7 => (15,4,-4,0)
  | 8 => (26,4,0,4)
  | _ => (21,4,-4,4)

def cols : ℕ → ℕ × Cap
  | 0 => (7,0,4,4)
  | 1 => (11,2,4,6)
  | 2 => (15,2,6,8)
  | 3 => (13,2,4,8)
  | 4 => (7,0,4,4)
  | 5 => (6,0,4,4)
  | 6 => (0,4,0,0)
  | 7 => (7,0,4,4)
  | 8 => (6,0,4,4)
  | _ => (6,0,4,4)

def atCell (i j : Fin 10) := Poly.coef (perm i.val) (perm j.val)
def bRow (i : Fin 10) := rows (perm i.val)
def bCol (j : Fin 10) := cols (perm j.val)

lemma each_budget : ∀ i j : Fin 10, (atCell i j).mass = 0 ∨
    ((atCell i j).mass ≤ 2^((bRow i).1+(bCol j).1) ∧
     (atCell i j).cap ≤ (bRow i).2 + (bCol j).2) := by
  decide +kernel

lemma entry_expands (p : Site) (i j : Fin 10) :
    Expand p (2^((bRow i).1+(bCol j).1)) ((bRow i).2 + (bCol j).2)
      ((atCell i j).val p.b (p.b^47) (p.b^1645)) ((atCell i j).real p) := by
  have h := (atCell i j).expands p
  rcases each_budget i j with h0|⟨h1,h2⟩
  · rw [h0] at h
    exact h.of_zero_size
  · exact h.mono h1 h2

lemma total_degrees :
    (∑ i : Fin 10, (bRow i).2) + (∑ j : Fin 10, (bCol j).2) = (46,34,114) := by
  simp only [Fin.sum_univ_succ, Finset.sum_empty, Finset.univ_eq_empty]
  decide +kernel

lemma total_mass :
    (∑ i : Fin 10, (bRow i).1) + (∑ j : Fin 10, (bCol j).1) = 356 := by
  simp only [Fin.sum_univ_succ, Finset.sum_empty, Finset.univ_eq_empty]
  decide +kernel

end PlanarStar
