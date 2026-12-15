import SimilarityOverlap
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/similarity-overlap/Audit.lean
The four local libraries below are all local modules in the import closure.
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
    if (`SimilarityOverlap).isPrefixOf mod || (`DiagonalDimension).isPrefixOf mod ||
        (`PadicOverlap).isPrefixOf mod ||
       (`DiagonalOverlap).isPrefixOf mod then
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
      if (`SimilarityOverlap).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 42 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms SimilarityOverlap.path_cover
#print axioms SimilarityOverlap.Scales.Lacunary.inj
#print axioms SimilarityOverlap.Scales.Table.count
#print axioms SimilarityOverlap.Scales.occupied_bound
#print axioms SimilarityOverlap.Tree.mgf_sum
#print axioms SimilarityOverlap.Tree.mark_pay
#print axioms SimilarityOverlap.Tree.mark_prob
#print axioms SimilarityOverlap.Tree.refBill_sum
#print axioms SimilarityOverlap.Tree.total_gain
#print axioms SimilarityOverlap.Tree.Tests.detect
#print axioms SimilarityOverlap.Tree.retained_card
#print axioms SimilarityOverlap.Tree.tests_of_lists
#print axioms SimilarityOverlap.Schedule.charge
#print axioms SimilarityOverlap.Band.calibration
#print axioms SimilarityOverlap.Band.moment_threshold
#print axioms SimilarityOverlap.Band.finiteCharge
#print axioms SimilarityOverlap.Band.averagedCharge
#print axioms SimilarityOverlap.Band.total
