import PrunedPins
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/pruned-pins/Audit.lean
Only PrunedPins and its submodules are local in this closure.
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
    if (`PrunedPins).isPrefixOf mod then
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
      if (`PrunedPins).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 10 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms PrunedPins.exclusive
#print axioms PrunedPins.prune
#print axioms PrunedPins.syndetic
#print axioms PrunedPins.pt_small
#print axioms PrunedPins.pt_sep
#print axioms PrunedPins.old_exact
#print axioms PrunedPins.late_small
#print axioms PrunedPins.exists_good
#print axioms PrunedPins.countable
#print axioms PrunedPins.compact
#print axioms PrunedPins.avoids
#print axioms PrunedPins.rescale
#print axioms PrunedPins.middle
#print axioms PrunedPins.coded
#print axioms PrunedPins.uniform_gap
#print axioms PrunedPins.cover_steps
#print axioms PrunedPins.gap_dim
#print axioms PrunedPins.pinned
#print axioms PrunedPins.plane_exponent
#print axioms PrunedPins.count_packet
#print axioms PrunedPins.growth
#print axioms PrunedPins.big
#print axioms PrunedPins.question_17_9_3
