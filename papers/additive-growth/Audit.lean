import AdditiveGrowth
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/additive-growth/Audit.lean
The local library below is the only local library in the import closure.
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
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`AdditiveGrowth).isPrefixOf mod then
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
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 23 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms AdditiveGrowth.scale_growth
#print axioms AdditiveGrowth.log_growth
#print axioms AdditiveGrowth.criterion
#print axioms AdditiveGrowth.expands.avoids
#print axioms AdditiveGrowth.avoids.expands
#print axioms AdditiveGrowth.uniform_many
#print axioms AdditiveGrowth.metric_many
#print axioms AdditiveGrowth.many_log
#print axioms AdditiveGrowth.chainBound.avoids
#print axioms AdditiveGrowth.budget
#print axioms AdditiveGrowth.palette_bound
#print axioms AdditiveGrowth.sensors
#print axioms AdditiveGrowth.light_ball
#print axioms AdditiveGrowth.radius
#print axioms AdditiveGrowth.simultaneous_dilates
#print axioms AdditiveGrowth.tests_gain
#print axioms AdditiveGrowth.tests_lower
#print axioms AdditiveGrowth.branch_score
