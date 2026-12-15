import TangentMedian
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/tangent-median/Audit.lean
Only TangentMedian and its submodules are local in this closure.
CollectAxioms traverses types and proof terms, including imported dependencies.
The separate leanchecker --fresh command replays declarations in a clean kernel.
-/

open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut m := 0
  let mut k := 0
  let mut ts := 0
  let mut own := 0
  let mut ownTs := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`TangentMedian).isPrefixOf mod then
      let mut n := 0
      let mut t := 0
      for name in data.constNames do
        let some ci := env.checked.get.find? name | throwError "missing {name}"
        if ci.isUnsafe then throwError "unsafe {name}"
        match ci with
        | .axiomInfo _ => throwError "axiom {name}"
        | .thmInfo _ => t := t+1
        | _ => pure ()
        let (_, st) := ((CollectAxioms.collect name).run env).run audit
        audit := st
        n := n+1
      logInfo m!"module: {mod} constants: {n} proof constants: {t}"
      m := m+1
      k := k+n
      ts := ts+t
      if (`TangentMedian).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 9 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms TangentMedian.Rail.foot
#print axioms TangentMedian.Rail.flip
#print axioms TangentMedian.Foot.right_regular
#print axioms TangentMedian.Foot.right
#print axioms TangentMedian.Foot.left
#print axioms TangentMedian.Rail.excess
#print axioms TangentMedian.Foot.height_sq
#print axioms TangentMedian.Foot.side_regular
#print axioms TangentMedian.Foot.one_side
#print axioms TangentMedian.Format.pivot
#print axioms TangentMedian.Format.charge
#print axioms TangentMedian.Window.tie
#print axioms TangentMedian.local_price
#print axioms TangentMedian.quadratic_defect
#print axioms TangentMedian.bary_price
#print axioms TangentMedian.odd_weights
#print axioms TangentMedian.odd_upper
#print axioms TangentMedian.odd_lower
#print axioms TangentMedian.accessory
