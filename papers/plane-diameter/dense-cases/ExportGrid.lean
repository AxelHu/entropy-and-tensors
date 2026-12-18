import Lean.Data.Json
import PlaneDiameter.UpperCases
import PlaneDiameter.UpperRecurrence
open Lean PlaneDiameter.UpperCases PlaneDiameter.UpperGridData PlaneDiameter.UpperRecurrence

def main (args : List String) : IO Unit := do
  let [sn,sa,sb,sc] := args | throw (IO.userError "expected n, a, b, c")
  let [some n,some a,some b,some c] := [sn.toNat?,sa.toNat?,sb.toNat?,sc.toNat?] |
    throw (IO.userError "expected integers")
  let grid := fastGridRec n (gridWidth n) (sortedTriple a b c)
  IO.println (Json.arr (grid.map fun (x,y) => Json.arr #[toJson x,toJson y])).compress
