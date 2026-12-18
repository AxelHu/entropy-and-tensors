import PlaneDiameter.UpperGridData

/-! The upper comparison is reduced to integer row tests with the actual
rounded distance matrix. These functions do not trust the source of a
proposed charge vector. -/

namespace PlaneDiameter.UpperRowCheck

open UpperDistance UpperGridData

def mass : ℤ := 10^12
def resolution : ℤ := 10^14
def boundNum (n : ℕ) : ℤ := 66752760000 - 400000*(n:ℤ)^2 - 1

def rowDot (p : Array (ℤ × ℤ)) (z : Array ℤ) (i : ℕ) : ℤ :=
  (Array.range z.size).foldl (fun ans j => ans + z[j]! * pointDist p[i]! p[j]!) 0

def allRows (p : Array (ℤ × ℤ)) (z : Array ℤ) : Array ℤ :=
  (Array.range z.size).map (rowDot p z)

def signedFee (r z : Array ℤ) : ℤ :=
  (Array.range z.size).foldl (fun ans i => ans + z[i]! * r[i]!) 0

def rowOK (n : ℕ) (fee row : ℤ) : Bool :=
  decide ((2*mass*row-fee)*10^11 ≤ boundNum n * resolution * mass^2)

def upperCheckGivenRows (n size : ℕ) (z r : Array ℤ) : Bool :=
  let f := signedFee r z
  size == z.size &&
  z.foldl (· + ·) 0 == mass &&
  decide (z.foldl (fun acc v => acc+(v.natAbs:ℤ)) 0 ≤ 2*mass) &&
  r.all (rowOK n f)

def upperCheck (n : ℕ) (p : Array (ℤ × ℤ)) (z : Array ℤ) : Bool :=
  upperCheckGivenRows n p.size z (allRows p z)

end PlaneDiameter.UpperRowCheck
