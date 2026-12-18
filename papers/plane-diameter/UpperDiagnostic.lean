import Lean.Data.Json
import PlaneDiameter.UpperCases
import PlaneDiameter.UpperFastCheck

open PlaneDiameter.UpperCases PlaneDiameter.UpperFastCheck PlaneDiameter.UpperGridData Lean

def readRecord (line : String) : Except String (Case × Array ℤ) := do
  let r ← (← Json.parse line).getArr?
  let n ← r[0]!.getNat?
  let a ← r[1]!.getNat?
  let b ← r[2]!.getNat?
  let c ← r[3]!.getNat?
  let arr ← r[4]!.getArr?
  let w ← arr.mapM Json.getInt?
  return (⟨n,a,b,c⟩,w)

/-- Untrusted runtime diagnostic, not kernel certification. -/
def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a JSONL weight proposal")
  let t ← IO.FS.readFile path
  let mut n := 0
  let mut seen : List Case := []
  for l in t.splitOn "\n" do
    if l.isEmpty then continue
    let (r,w) ← IO.ofExcept (readRecord l)
    seen := r :: seen
    let p := gridCoords r.n (gridWidth r.n) (sortedTriple r.a r.b r.c)
    unless fastCheck r.n p w do
      throw (IO.userError s!"integer check failed at {repr r}")
    n := n+1
    if n % 20 == 0 then IO.println s!"native diagnostic only: {n}"
  unless seen.reverse == checkedCases do
    throw (IO.userError "mismatch: sorted case coverage")
  IO.println s!"native diagnostic only: {n} accepted"
