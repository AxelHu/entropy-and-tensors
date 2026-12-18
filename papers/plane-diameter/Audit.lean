import PlaneDiameter
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/plane-diameter/Audit.lean
The local closure is PlaneDiameter and seven SteinerMatching modules.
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
    if (`PlaneDiameter).isPrefixOf mod || (`SteinerMatching).isPrefixOf mod then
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
      if (`PlaneDiameter).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 86 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms PlaneDiameter.main
#print axioms PlaneDiameter.unique
#print axioms PlaneDiameter.maximum
#print axioms PlaneDiameter.equality
#print axioms PlaneDiameter.roundness
#print axioms PlaneDiameter.jung_plane
#print axioms PlaneDiameter.discounted
#print axioms PlaneDiameter.global_angle
#print axioms PlaneDiameter.global_diameter
#print axioms PlaneDiameter.global_stability
#print axioms PlaneDiameter.atomic_limit
#print axioms PlaneDiameter.extend_limit
#print axioms PlaneDiameter.Tables.tests
#print axioms PlaneDiameter.uniform_price
#print axioms PlaneDiameter.enclosed
#print axioms PlaneDiameter.alignment
#print axioms PlaneDiameter.disk_limit
#print axioms PlaneDiameter.price_node
#print axioms PlaneDiameter.UpperTest.bound
#print axioms PlaneDiameter.LowerTest.bound

#print axioms PlaneDiameter.lower_test_certified
#print axioms PlaneDiameter.tables_iff_upper

#print axioms PlaneDiameter.conic_price_lower

#print axioms PlaneDiameter.UpperTaylor.unit_rounded
#print axioms PlaneDiameter.UpperDistance.matrix_error
#print axioms PlaneDiameter.UpperMarks.grid_panels
#print axioms PlaneDiameter.UpperRowProof.upper_sound
#print axioms PlaneDiameter.UpperAssembly.certified_panel_grid

#print axioms PlaneDiameter.UpperCases.num_cases
#print axioms PlaneDiameter.UpperInvariance.panels_mirror
#print axioms PlaneDiameter.UpperGlobal.tables_from_fast_cases
#print axioms PlaneDiameter.UpperDistanceCert.certCheck_sound
#print axioms PlaneDiameter.UpperRecurrence.fastGridRec_eq
