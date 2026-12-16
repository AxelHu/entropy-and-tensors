import RotationClouds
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
    if (`RotationClouds).isPrefixOf mod then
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
  unless m == 16 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms RotationClouds.sim
#print axioms RotationClouds.sim_bijective
#print axioms RotationClouds.mod_check
#print axioms RotationClouds.orbit_inj
#print axioms RotationClouds.word_inj
#print axioms RotationClouds.attractor
#print axioms RotationClouds.sim_unique
#print axioms RotationClouds.grid
#print axioms RotationClouds.cloud_count
#print axioms RotationClouds.box_bound
#print axioms RotationClouds.box_limit
#print axioms RotationClouds.tendsto_local
#print axioms RotationClouds.rate_lower
#print axioms RotationClouds.rate_gap
#print axioms RotationClouds.arbitrarily_small
#print axioms RotationClouds.rotation_clouds
