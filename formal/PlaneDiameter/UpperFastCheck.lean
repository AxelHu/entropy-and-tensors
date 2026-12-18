import PlaneDiameter.UpperRowCheck

/-! Sequential representation of the same row test. In the Lean kernel
an array access can reduce through its underlying list; do not index
that list afresh inside each inner product. -/

namespace PlaneDiameter.UpperFastCheck

open UpperDistance UpperRowCheck

def fastRow (pz : List ((ℤ × ℤ) × ℤ)) (u : ℤ × ℤ) : ℤ :=
  pz.foldl (fun s v => s + v.2 * pointDist u v.1) 0

def fastRows (p : Array (ℤ × ℤ)) (z : Array ℤ) : Array ℤ :=
  let pz := p.toList.zip z.toList
  (p.toList.map (fastRow pz)).toArray

def fastCheck (n : ℕ) (p : Array (ℤ × ℤ)) (z : Array ℤ) : Bool :=
  upperCheckGivenRows n p.size z (fastRows p z)

end PlaneDiameter.UpperFastCheck
