import ChannelFlags
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/channel-flags/Audit.lean
Only ChannelFlags, ProductFlags and their submodules are local in this closure.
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
    if (`ChannelFlags).isPrefixOf mod || (`ProductFlags).isPrefixOf mod then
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
      if (`ChannelFlags).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 30 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms ChannelFlags.split_rank
#print axioms ChannelFlags.Atlas.nonsingular
#print axioms ChannelFlags.Atlas.right_bill
#print axioms ChannelFlags.Atlas.left_bill
#print axioms ChannelFlags.Cheap.live
#print axioms ChannelFlags.Cheap.cut_left
#print axioms ChannelFlags.Cheap.cut_right
#print axioms ChannelFlags.Cheap.frozen
#print axioms ChannelFlags.Cheap.prepaid
#print axioms ChannelFlags.Cheap.interval
#print axioms ChannelFlags.interval_bound
#print axioms ChannelFlags.Regular.schedule
#print axioms ChannelFlags.regular
#print axioms ChannelFlags.Regular.late
#print axioms ChannelFlags.Regular.optimal
#print axioms ChannelFlags.interval
#print axioms ChannelFlags.optimal
#print axioms ChannelFlags.peak
#print axioms ChannelFlags.finite_bound
#print axioms ChannelFlags.rigidity
#print axioms ChannelFlags.skinny
#print axioms ChannelFlags.estimate
#print axioms ChannelFlags.slice_distance
