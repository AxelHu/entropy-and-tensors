import DiagonalOverlap
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/diagonal-overlap/Audit.lean
The two local libraries below are all local modules in the import closure.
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
    if (`DiagonalOverlap).isPrefixOf mod || (`PadicOverlap).isPrefixOf mod then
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
      if (`DiagonalOverlap).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 33 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms DiagonalOverlap.observed_probability
#print axioms DiagonalOverlap.observed_certificate
#print axioms DiagonalOverlap.retain_decision
#print axioms DiagonalOverlap.conditional_independence
#print axioms DiagonalOverlap.retained_cell
#print axioms DiagonalOverlap.BitExample.one_bit
#print axioms DiagonalOverlap.invariant_coordinate
#print axioms DiagonalOverlap.exact_cut
