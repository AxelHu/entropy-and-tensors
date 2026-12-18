import Staircase
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/staircase/Audit.lean
Only Staircase and its submodules are local in this closure.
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
    if (`Staircase).isPrefixOf mod then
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
      if (`Staircase).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 16 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms Staircase.stair_deriv
#print axioms Staircase.stair_lip
#print axioms Staircase.stair_eq
#print axioms Staircase.stair_lower
#print axioms Staircase.F_contract
#print axioms Staircase.G_contract
#print axioms Staircase.F_reverse
#print axioms Staircase.G_reverse
#print axioms Staircase.F_deriv
#print axioms Staircase.G_deriv
#print axioms Staircase.K_invariant
#print axioms Staircase.K_unique
#print axioms Staircase.K_strong
#print axioms Staircase.K_nontrivial
#print axioms Staircase.shelf_hor
#print axioms Staircase.node_near
#print axioms Staircase.node_size
#print axioms Staircase.crater
#print axioms Staircase.crater_eu
#print axioms Staircase.annulus
#print axioms Staircase.lower_fails
#print axioms Staircase.not_uniform
#print axioms Staircase.regular_maps
#print axioms Staircase.diagonal
#print axioms Staircase.onto

#print axioms Staircase.lower_spectrum_fails

#print axioms Staircase.CriticalEstimates.calibrated_triangular
#print axioms Staircase.CriticalEstimates.uniform_resonance_geometric
#print axioms Staircase.CriticalEstimates.uniform_adjacent_gap
