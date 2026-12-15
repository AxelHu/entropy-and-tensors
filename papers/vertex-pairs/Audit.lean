import VertexPairs
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/vertex-pairs/Audit.lean
Only VertexPairs and its submodules are local in this closure.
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
    if (`VertexPairs).isPrefixOf mod then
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
      if (`VertexPairs).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 11 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms VertexPairs.counterexample
#print axioms VertexPairs.Triangle.planar
#print axioms VertexPairs.Gram.strict
#print axioms VertexPairs.Gram.row
#print axioms VertexPairs.Gram.diameter
#print axioms VertexPairs.Gram.edge
#print axioms VertexPairs.Gram.vertex
#print axioms VertexPairs.Gram.ww_bounds
#print axioms VertexPairs.Gram.vw_bounds
#print axioms VertexPairs.savings
#print axioms VertexPairs.perturb
#print axioms VertexPairs.Triangle.row_sum
#print axioms VertexPairs.Triangle.diameter
#print axioms VertexPairs.simplex
#print axioms VertexPairs.Table.checks
#print axioms VertexPairs.Table.total
#print axioms VertexPairs.Table.dual
#print axioms VertexPairs.Table.rows
#print axioms VertexPairs.Table.distances
#print axioms VertexPairs.Table.multiplicity
#print axioms VertexPairs.Table.bound
#print axioms VertexPairs.Table.priced
