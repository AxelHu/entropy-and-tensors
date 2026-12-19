import ParabolicLayers
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building ParabolicLayers, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/parabolic-layers/Audit.lean
The full local library in the dependency closure is audited below.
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
    if [`ParabolicLayers, `DiagonalDimension, `RealOverlap, `AffineOverlap,
      `DiagonalOverlap, `PadicOverlap].any (·.isPrefixOf mod) then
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
  unless m == 206 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms ParabolicLayers.witness
#print axioms ParabolicLayers.branch_bijective
#print axioms ParabolicLayers.branch_contracts
#print axioms ParabolicLayers.noncommuting
#print axioms ParabolicLayers.vertical_only
#print axioms ParabolicLayers.exponential_separation
#print axioms ParabolicLayers.act_gap
#print axioms ParabolicLayers.exponents
#print axioms ParabolicLayers.predicted
#print axioms ParabolicLayers.fixed
#print axioms ParabolicLayers.no_quad
#print axioms ParabolicLayers.plane_light
#print axioms ParabolicLayers.line_light
#print axioms ParabolicLayers.balance
#print axioms ParabolicLayers.plane_cover
#print axioms ParabolicLayers.plane_local
#print axioms ParabolicLayers.line_local
#print axioms ParabolicLayers.euclidean_local
#print axioms ParabolicLayers.plane_dimension
#print axioms ParabolicLayers.projection_dimension
#print axioms ParabolicLayers.conjugacy
#print axioms ParabolicLayers.covariant
#print axioms ParabolicLayers.classify
#print axioms ParabolicLayers.straighten

#print axioms ParabolicLayers.rigidity

#print axioms ParabolicLayers.algebraic_curve_null
