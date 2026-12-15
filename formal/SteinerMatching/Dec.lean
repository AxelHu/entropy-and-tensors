import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

set_option maxHeartbeats 10000000
set_option maxRecDepth 8000
namespace SteinerMatching
namespace Small

def cmin (d : ℕ) : ℚ := (Nat.sqrt (20000000000*d/(d+1)) : ℚ)/100000
def smax (k : ℕ) : ℚ := ((Nat.sqrt (1200*(k-3)-1) : ℚ)+1)/20
def p (k x : ℚ) := 2*k/(k+1)*(1-x)^2
def ell (k b : ℚ) := 9/(1-(k-3)^2/(b-9/(1-(k-3)^2/b)))
def improve (k d l h b : ℚ) :=
  (k*(k-2) - 2*l*(k-6)*ell k b + h^2*b^2/4)/(p d l-1+6*l)
def check (k d l h b s D T : ℚ) : ℕ → Bool
| 0 => decide (b<k^2) || (let u := min (3*(k-3)*h) (3*s/7)
   decide (T<8*D-4*h*(b-k^2)-12*u+14*u^2/s))
| r+1 => check k d l h b s D T 0 ||
    check k d l h (min b (improve k d l h b)) s D T r
def iters (k : ℕ) := if k=8 then 2 else if k=10 then 1 else 0
def leaf (K d : ℕ) (l h : ℚ) :=
  let k:ℚ:=K
  let a := 3*(k-3)/k
  let e := p d h/(1-a*l)
  let D := 3/k*((k-6)*cmin d*(1-h)+3*e)
  let T := (8-4*l)*p d l
  decide (2*(1-1/k)-2*a*l<e) ||
  decide (T < 4*D+min 0 (5/3-16/k)*3*(k-3)*h) ||
  check k d l h (k*(k-2)/(p d l-1+9*l/2)) (smax K) D T (iters K)
def tree (k d : ℕ) (l h : ℚ) : ℕ → Bool
| 0 => leaf k d l h
| n+1 => leaf k d l h || (tree k d l ((l+h)/2) n && tree k d ((l+h)/2) h n)

def dims (k : ℕ) := (List.range (k-4)).all fun i => tree k (i+3) 0 (5/18) 10
def grid := (List.range 9).all fun i => dims (2*i+6)
theorem grid_eq : grid = true := by decide +kernel

end Small
end SteinerMatching
