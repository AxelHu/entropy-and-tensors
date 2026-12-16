import ArithmeticCloud
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/arithmetic-cloud/Audit.lean
Only ArithmeticCloud and its submodules are local in this closure.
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
    if (`ArithmeticCloud).isPrefixOf mod then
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
      if (`ArithmeticCloud).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 22 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms ArithmeticCloud.Q.val_injective
#print axioms ArithmeticCloud.Q.words_card
#print axioms ArithmeticCloud.Q.associates
#print axioms ArithmeticCloud.Q.card_units
#print axioms ArithmeticCloud.Q.mem_units
#print axioms ArithmeticCloud.Q.gap_formula
#print axioms ArithmeticCloud.Binary.card_roots
#print axioms ArithmeticCloud.Binary.card_form
#print axioms ArithmeticCloud.Binary.divisor_budget
#print axioms ArithmeticCloud.Binary.cost_budget
#print axioms ArithmeticCloud.Q.slab
#print axioms ArithmeticCloud.Q.multiplicity
#print axioms ArithmeticCloud.Q.axis_bound
#print axioms ArithmeticCloud.Q.angle_bound
#print axioms ArithmeticCloud.matrix_isometry
#print axioms ArithmeticCloud.rotation_isometry
#print axioms ArithmeticCloud.axis_link
#print axioms ArithmeticCloud.angle_link
#print axioms ArithmeticCloud.uniform_price
#print axioms ArithmeticCloud.simultaneous
#print axioms ArithmeticCloud.Packets.lift
