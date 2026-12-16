import TriangleClouds
import Lean.Util.CollectAxioms

/-! Supplementary kernel dependency audit. Not imported by any proof. -/
open Lean

run_cmd do
  let env ← getEnv
  let mut audit : CollectAxioms.State := {}
  let mut m := 0
  let mut k := 0
  let mut ts := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`TriangleClouds).isPrefixOf mod then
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
  unless m == 22 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms TriangleClouds.cubic_root
#print axioms TriangleClouds.norm_formula
#print axioms TriangleClouds.conj_form
#print axioms TriangleClouds.growth
#print axioms TriangleClouds.representation
#print axioms TriangleClouds.odd_norm
#print axioms TriangleClouds.value_lower
#print axioms TriangleClouds.coordinate
#print axioms TriangleClouds.coordinates_separated
#print axioms TriangleClouds.free
#print axioms TriangleClouds.attractor
#print axioms TriangleClouds.sim_unique
#print axioms TriangleClouds.vertical
#print axioms TriangleClouds.axis_point
#print axioms TriangleClouds.cluster
#print axioms TriangleClouds.count
#print axioms TriangleClouds.box_bound
#print axioms TriangleClouds.box_limit
#print axioms TriangleClouds.tendsto_local
#print axioms TriangleClouds.full_rate
#print axioms TriangleClouds.full
#print axioms TriangleClouds.strict_bound
#print axioms TriangleClouds.triangle_clouds
