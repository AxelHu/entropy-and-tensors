import ReuleauxGaps
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/reuleaux-gaps/Audit.lean
Only ReuleauxGaps and its submodules are local in this closure.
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
    if (`ReuleauxGaps).isPrefixOf mod then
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
      if (`ReuleauxGaps).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 23 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms ReuleauxGaps.hardy_span
#print axioms ReuleauxGaps.test_span
#print axioms ReuleauxGaps.no_positive_test
#print axioms ReuleauxGaps.local_kernel
#print axioms ReuleauxGaps.W_pos
#print axioms ReuleauxGaps.corner_bound
#print axioms ReuleauxGaps.integrated
#print axioms ReuleauxGaps.no_positive_density
#print axioms ReuleauxGaps.J_row
#print axioms ReuleauxGaps.charge_bound
#print axioms ReuleauxGaps.energy
#print axioms ReuleauxGaps.pole
#print axioms ReuleauxGaps.mean_zero
#print axioms ReuleauxGaps.not_integrable
#print axioms ReuleauxGaps.row_grows
#print axioms ReuleauxGaps.sign_changes
#print axioms ReuleauxGaps.endpoint
#print axioms ReuleauxGaps.forced_integrability
#print axioms ReuleauxGaps.oscillation
