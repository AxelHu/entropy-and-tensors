import GraphMenus
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/graph-menus/Audit.lean
Only GraphMenus and its submodules are local in this closure.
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
    if (`GraphMenus).isPrefixOf mod then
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
      if (`GraphMenus).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 15 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms GraphMenus.variance
#print axioms GraphMenus.weighted_schwarz
#print axioms GraphMenus.pair_bound
#print axioms GraphMenus.weighted_core
#print axioms GraphMenus.weighted_bound
#print axioms GraphMenus.dilation
#print axioms GraphMenus.effective_cost
#print axioms GraphMenus.euclidean_cn
#print axioms GraphMenus.simplex_median
#print axioms GraphMenus.simplex_graph
#print axioms GraphMenus.no_smaller_inflation
#print axioms GraphMenus.round_up
#print axioms GraphMenus.ray_net
#print axioms GraphMenus.uniform
#print axioms GraphMenus.menu_upper
#print axioms GraphMenus.menu_lower
#print axioms GraphMenus.choose_block
#print axioms GraphMenus.menu_transfer
#print axioms GraphMenus.weighted_transfer
#print axioms GraphMenus.graph_transfer
#print axioms GraphMenus.Trim.clamp
#print axioms GraphMenus.Trim.tail
#print axioms GraphMenus.Trim.pair_defect
#print axioms GraphMenus.Trim.sum_bound
#print axioms GraphMenus.Trim.cap_square
#print axioms GraphMenus.Trim.mix
#print axioms GraphMenus.Trim.defect_sum
#print axioms GraphMenus.Trim.energy
#print axioms GraphMenus.Trim.capped
