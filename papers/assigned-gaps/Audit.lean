import AssignedGaps
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/assigned-gaps/Audit.lean
Only AssignedGaps and its submodules are local in this closure.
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
    if (`AssignedGaps).isPrefixOf mod then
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
      if (`AssignedGaps).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 18 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms AssignedGaps.two_clocks
#print axioms AssignedGaps.thin
#print axioms AssignedGaps.reserve_tail
#print axioms AssignedGaps.simultaneous
#print axioms AssignedGaps.full_period
#print axioms AssignedGaps.harvest
#print axioms AssignedGaps.head
#print axioms AssignedGaps.combine
#print axioms AssignedGaps.frame_compat
#print axioms AssignedGaps.controls_disjoint
#print axioms AssignedGaps.phase_window
#print axioms AssignedGaps.steer_macro
#print axioms AssignedGaps.prefix_causal
#print axioms AssignedGaps.address
#print axioms AssignedGaps.prefix_bound
#print axioms AssignedGaps.steer_all
#print axioms AssignedGaps.steering
#print axioms AssignedGaps.balance
