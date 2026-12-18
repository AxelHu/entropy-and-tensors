import PlaneDiameter.UpperCoordinates

/-! Exact rational implementation of the upper table's sampling order.
The externally optimized integer weights may be used as proposals, but the
grid is not obtained from a floating-point arithmetic or geometry oracle. -/

namespace PlaneDiameter.UpperGridData

open UpperTaylor UpperCoordinates

inductive Label where
  | inner (j : Fin 3) (i : ℕ)
  | outer (j : Fin 3) (i : ℕ)
  deriving DecidableEq, Repr

def gridWidth (n : ℕ) : ℕ := (n+1)/2
def thetaSeed (n : ℕ) : ℚ := (n:ℚ)^2/500
def betaSeed (n : ℕ) : ℚ := (piSeed-thetaSeed n)/6
def angleSeed (n m : ℕ) (k : Fin 3 → ℕ) (j : Fin 3) : ℚ :=
  (2*piSeed*(j.val:ℚ))/3 + thetaSeed n * (((k j:ℚ)-(k (j-1):ℚ))/(3*m))

def innerParts (n : ℕ) : ℕ := (524+n-1)/n
def outerParts (n m a : ℕ) : ℕ := (n*(m-a)+m-1)/m

def upperLabels (n m : ℕ) (k : Fin 3 → ℕ) : List Label :=
  (List.finRange 3).flatMap fun j =>
    (List.range (innerParts n)).map (.inner j) ++
    (List.range (outerParts n m (k j))).map (.outer j)

def innerAngleSeed (n m : ℕ) (k : Fin 3 → ℕ) (j : Fin 3) (i : ℕ) : ℚ :=
  let l : ℚ := innerParts n
  angleSeed n m k j + betaSeed n * ((2*(i:ℚ)-l)/l)

def outerAngleSeed (n m : ℕ) (k : Fin 3 → ℕ) (j : Fin 3) (i : ℕ) : ℚ :=
  angleSeed n m k j + 2*betaSeed n +
    thetaSeed n * ((((m:ℚ)-(k j:ℚ))*(i:ℚ))/(m * (outerParts n m (k j):ℚ)))

def coord (n m : ℕ) (k : Fin 3 → ℕ) : Label → ℤ × ℤ
  | .inner j i => innerDigits (innerAngleSeed n m k j i) (angleSeed n m k j) (betaSeed n)
  | .outer j i => outerDigits (outerAngleSeed n m k j i) (betaSeed n)

def gridCoords (n m : ℕ) (k : Fin 3 → ℕ) : Array (ℤ × ℤ) :=
  ((upperLabels n m k).map (coord n m k)).toArray

def sortedTriple (a b c : ℕ) (j : Fin 3) : ℕ :=
  if j.val=0 then a else if j.val=1 then b else c

end PlaneDiameter.UpperGridData
