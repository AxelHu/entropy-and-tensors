import PolygonStar
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/polygon-star/Audit.lean
Only StarRatio, PlanarStar, PolygonStar and their submodules are local in this closure.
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
    if (`PolygonStar).isPrefixOf mod || (`PlanarStar).isPrefixOf mod || (`StarRatio).isPrefixOf mod then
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
      if (`PolygonStar).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 121 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms PolygonStar.optimal
#print axioms PolygonStar.finite_all
#print axioms PolygonStar.rigidity
#print axioms PolygonStar.shape
#print axioms PolygonStar.critical_shape
#print axioms PolygonStar.common_radius
#print axioms PolygonStar.Tour.pure_bound
#print axioms PolygonStar.Tour.unique_angles
#print axioms PolygonStar.signed_chord
#print axioms PolygonStar.signed_kernel
#print axioms PolygonStar.Critical.stress
#print axioms PolygonStar.finite_gain
#print axioms PolygonStar.Contact.balanced
#print axioms PolygonStar.Contact.closed_face
#print axioms PolygonStar.Contact.Setup.refund
#print axioms PolygonStar.Contact.nonneg
#print axioms PolygonStar.Contact.leading
#print axioms PolygonStar.Margins.accepts
#print axioms PolygonStar.Margins.on_chart
#print axioms PlanarStar.Plan.exhaust
#print axioms PlanarStar.Plan.no_gain_sharp
#print axioms PlanarStar.Plan.improved
#print axioms PlanarStar.test_qualified
#print axioms PlanarStar.gram_K_nonneg
