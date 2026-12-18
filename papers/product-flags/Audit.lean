import ProductFlags
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/product-flags/Audit.lean
Only ProductFlags and its submodules are local in this closure.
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
    if (`ProductFlags).isPrefixOf mod then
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
      if (`ProductFlags).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 20 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms ProductFlags.transfer
#print axioms ProductFlags.avoid_sets
#print axioms ProductFlags.avoid_vectors
#print axioms ProductFlags.group_jump
#print axioms ProductFlags.vector_jump
#print axioms ProductFlags.group_schedule
#print axioms ProductFlags.linear_schedule
#print axioms ProductFlags.Schedule.late
#print axioms ProductFlags.law
#print axioms ProductFlags.mean
#print axioms ProductFlags.optimum_mean
#print axioms ProductFlags.optimum_law
#print axioms ProductFlags.Schedule.optimal
#print axioms ProductFlags.thread
#print axioms ProductFlags.forced
#print axioms ProductFlags.group_example
#print axioms ProductFlags.linear_example
#print axioms ProductFlags.attains

#print axioms ProductFlags.Asymptotic.discrete_mean_eventual
#print axioms ProductFlags.Asymptotic.discrete_frequency_eventual
#print axioms ProductFlags.Asymptotic.discrete_dyadic_limits
#print axioms ProductFlags.Rigidity.schedule_rigidity
#print axioms ProductFlags.Rigidity.dyadic_equality
#print axioms ProductFlags.Rigidity.normalized_product_subgroup
#print axioms ProductFlags.Chains.group_chain
#print axioms ProductFlags.Chains.linear_chain
#print axioms ProductFlags.StabilityGap.near_optimal
#print axioms ProductFlags.FieldGraph.square_graph
#print axioms ProductFlags.FieldGraph.square_span
