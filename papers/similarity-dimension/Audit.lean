import SimilarityDimension
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/similarity-dimension/Audit.lean
The seven local libraries below are all local modules in the import closure.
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
    if (`SimilarityDimension).isPrefixOf mod || (`SimilarityOverlap).isPrefixOf mod ||
       (`DiagonalDimension).isPrefixOf mod || (`PadicOverlap).isPrefixOf mod ||
       (`DiagonalOverlap).isPrefixOf mod || (`RealOverlap).isPrefixOf mod ||
       (`AffineOverlap).isPrefixOf mod then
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
      if (`SimilarityDimension).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 459 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms SimilarityDimension.similarity_dimension_explicit
#print axioms SimilarityDimension.hub_exists
#print axioms SimilarityDimension.active_arc
#print axioms SimilarityDimension.SIFS.similarity_dimension
#print axioms SimilarityDimension.SIFS.coding_dimension
#print axioms SimilarityDimension.SIFS.invariant_minimum
#print axioms SimilarityDimension.SIFS.coset_rate
#print axioms SimilarityDimension.SIFS.same_coset
#print axioms SimilarityDimension.SIFS.stable_iff
#print axioms SimilarityDimension.SIFS.local_law
#print axioms SimilarityDimension.SIFS.unique
#print axioms SimilarityDimension.SIFS.fixed_point
#print axioms SimilarityDimension.SIFS.code_limit
#print axioms SimilarityDimension.SIFS.strict_general
#print axioms SimilarityDimension.SIFS.strict_equality
#print axioms SimilarityDimension.SIFS.largest
#print axioms SimilarityDimension.SIFS.down_strict
#print axioms SimilarityDimension.SIFS.reading_limit
#print axioms SimilarityDimension.SIFS.uniform_gain
#print axioms SimilarityDimension.SIFS.dispersion
#print axioms SimilarityDimension.SIFS.no_shift
#print axioms SimilarityDimension.SIFS.effective_scales
#print axioms SimilarityDimension.SIFS.recognizes_active
#print axioms SimilarityDimension.SIFS.scan_eventually
#print axioms SimilarityDimension.SIFS.avoids
#print axioms SimilarityDimension.SIFS.power_net
#print axioms SimilarityDimension.SIFS.mixing
#print axioms SimilarityDimension.SIFS.quiet_active
#print axioms SimilarityDimension.SIFS.typical
#print axioms SimilarityDimension.SIFS.resists
#print axioms SimilarityDimension.SIFS.report_clash
