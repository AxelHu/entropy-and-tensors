import Lean.Data.Json
import PlaneDiameter.UpperRecurrence
open Lean PlaneDiameter.UpperGridData PlaneDiameter.UpperRecurrence
def main (args : List String) : IO Unit := do
  let [sn,sa,sb,sc] := args | throw (IO.userError "expected n, a, b, c")
  let [some n,some a,some b,some c] := [sn.toNat?,sa.toNat?,sb.toNat?,sc.toNat?] |
    throw (IO.userError "expected integers")
  let m := gridWidth n
  let k := sortedTriple a b c
  let parts := (List.finRange 3).flatMap (fun j => [innerParts n, outerParts n m (k j)])
  IO.println (toJson parts).compress
