import PlanarStar
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/planar-star/Audit.lean
Only StarRatio, PlanarStar and their submodules are local in this closure.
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
    if (`PlanarStar).isPrefixOf mod || (`StarRatio).isPrefixOf mod then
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
      if (`PlanarStar).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 78 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms PlanarStar.sharp_constant
#print axioms PlanarStar.all_upper
#print axioms PlanarStar.planar_constant
#print axioms PlanarStar.planar_finite
#print axioms PlanarStar.planar_gain
#print axioms PlanarStar.planar_lower
#print axioms PlanarStar.polygon
#print axioms PlanarStar.chord_plane
#print axioms PlanarStar.no_extremal
#print axioms PlanarStar.Extremal.stress
#print axioms PlanarStar.Plan.no_gain
#print axioms PlanarStar.Plan.D_lower
#print axioms PlanarStar.gram_concentration
#print axioms PlanarStar.Plan.estimate
#print axioms PlanarStar.test_qualified
#print axioms PlanarStar.transfer
#print axioms PlanarStar.Inside.interpolate
#print axioms PlanarStar.Inside.coercive
#print axioms PlanarStar.anchor_semi
#print axioms PlanarStar.chamber_zero
#print axioms PlanarStar.chamber_det
#print axioms PlanarStar.exact_sign
#print axioms PlanarStar.determinant_expands
#print axioms PlanarStar.run_eq_det
#print axioms PlanarStar.gram_K_nonneg
#print axioms PlanarStar.base_strict
#print axioms StarRatio.sharp_constant
