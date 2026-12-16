import OscillatingBox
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
    if (`OscillatingBox).isPrefixOf mod then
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
  unless m == 28 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms OscillatingBox.theta_sum
#print axioms OscillatingBox.G_bij
#print axioms OscillatingBox.sqG
#print axioms OscillatingBox.disjoint_G
#print axioms OscillatingBox.fixed_lift
#print axioms OscillatingBox.Fixed.unique
#print axioms OscillatingBox.pts_sep
#print axioms OscillatingBox.lower_plane
#print axioms OscillatingBox.lower_space
#print axioms OscillatingBox.D_split
#print axioms OscillatingBox.shear_bound
#print axioms OscillatingBox.digits
#print axioms OscillatingBox.tile_cover
#print axioms OscillatingBox.peak_budget
#print axioms OscillatingBox.wt_sum
#print axioms OscillatingBox.cheap
#print axioms OscillatingBox.cheap_space
#print axioms OscillatingBox.segment_lower
#print axioms OscillatingBox.Regular.large
#print axioms OscillatingBox.small
#print axioms OscillatingBox.witness
