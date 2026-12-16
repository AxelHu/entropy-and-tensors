import Pruning
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/pruning/Audit.lean
Only Pruning and its submodules are local in this closure.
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
    if (`Pruning).isPrefixOf mod then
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
      if (`Pruning).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 36 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms Pruning.Mix.independent
#print axioms Pruning.rounding
#print axioms Pruning.budget
#print axioms Pruning.scaled_absorb
#print axioms Pruning.rescale
#print axioms Pruning.branch
#print axioms Pruning.mass_pack
#print axioms Pruning.row_bound
#print axioms Pruning.graft_pair
#print axioms Pruning.graft_kernel
#print axioms Pruning.width_mono
#print axioms Pruning.one_tree
#print axioms Pruning.interpolate
#print axioms Pruning.compose
#print axioms Pruning.rate_bounds
#print axioms Pruning.cascade
#print axioms Pruning.profile_iff
#print axioms Pruning.family
#print axioms Pruning.energy_avg
#print axioms Pruning.second_total
#print axioms Pruning.select_energy
#print axioms Pruning.finite_energy
#print axioms Pruning.occupancy
#print axioms Pruning.sparse
#print axioms Pruning.bill_mono
#print axioms Pruning.cap_law
#print axioms Pruning.pulse_graft
#print axioms Pruning.assemble
#print axioms Pruning.threshold
#print axioms Pruning.peel
#print axioms Pruning.debts
#print axioms Pruning.ledger
#print axioms Pruning.update
#print axioms Pruning.sweep
#print axioms Pruning.rounds
#print axioms Pruning.envelope
#print axioms Pruning.trade
#print axioms Pruning.power_bound
#print axioms Pruning.harmonic
