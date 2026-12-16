import PowerCrust
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/analytic-craters/Audit.lean
Only PowerCrust and its submodules are local in this closure.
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
    if (`PowerCrust).isPrefixOf mod then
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
      if (`PowerCrust).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 14 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms PowerCrust.F_contract
#print axioms PowerCrust.G_contract
#print axioms PowerCrust.F_reverse
#print axioms PowerCrust.G_reverse
#print axioms PowerCrust.F_analytic
#print axioms PowerCrust.G_analytic
#print axioms PowerCrust.onto3
#print axioms PowerCrust.K_invariant
#print axioms PowerCrust.K_unique
#print axioms PowerCrust.K_nontrivial
#print axioms PowerCrust.K_strong
#print axioms PowerCrust.packing
#print axioms PowerCrust.missing
#print axioms PowerCrust.gap
#print axioms PowerCrust.Block.step
#print axioms PowerCrust.Block.extend
#print axioms PowerCrust.run_X
#print axioms PowerCrust.run_Y
#print axioms PowerCrust.square_zoom
#print axioms PowerCrust.boost
#print axioms PowerCrust.small_tag
#print axioms PowerCrust.ratio_choice
#print axioms PowerCrust.align
#print axioms PowerCrust.eu_compare
#print axioms PowerCrust.global_bounds
#print axioms PowerCrust.far
#print axioms PowerCrust.annulus
#print axioms PowerCrust.not_uniform
#print axioms PowerCrust.lower_fails
