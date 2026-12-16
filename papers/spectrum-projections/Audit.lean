import SlopeClouds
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
    if (`SlopeClouds).isPrefixOf mod then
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
  unless m == 19 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"
#print axioms SlopeClouds.bead_sep
#print axioms SlopeClouds.C_compact
#print axioms SlopeClouds.K_C
#print axioms SlopeClouds.K_compact
#print axioms SlopeClouds.K_lip
#print axioms SlopeClouds.cantor_packing
#print axioms SlopeClouds.upper_far
#print axioms SlopeClouds.packet_fine
#print axioms SlopeClouds.packet_coarse
#print axioms SlopeClouds.lower_cover
#print axioms SlopeClouds.spectrum_lower
#print axioms SlopeClouds.spectrum_full
#print axioms SlopeClouds.spectrum_far
#print axioms SlopeClouds.quasi_limit
#print axioms SlopeClouds.quasi_good
#print axioms SlopeClouds.quasi_far
#print axioms SlopeClouds.arc_obstruction
#print axioms SlopeClouds.no_ae_spectrum
#print axioms SlopeClouds.no_ae_quasi
#print axioms SlopeClouds.axis_unit
#print axioms SlopeClouds.direction_axis
#print axioms SlopeClouds.projection_failure
