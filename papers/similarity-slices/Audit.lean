import SimilaritySlices
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/similarity-slices/Audit.lean
The eight local libraries below are all local modules in the import closure.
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
    if (`SimilaritySlices).isPrefixOf mod || (`SimilarityDimension).isPrefixOf mod || (`SimilarityOverlap).isPrefixOf mod ||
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
      if (`SimilaritySlices).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 484 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms SimilarityDimension.hochman_1_3
#print axioms SimilarityDimension.similarity_exponent
#print axioms SimilarityDimension.slice_formula_explicit
#print axioms SimilarityDimension.SIFS.drop_slices
#print axioms SimilarityDimension.SIFS.full_slices
#print axioms SimilarityDimension.SIFS.exact_slice_lower
#print axioms SimilarityDimension.SIFS.slice_below
#print axioms SimilarityDimension.SIFS.sliced_packets
#print axioms SimilarityDimension.SIFS.joint_ball
#print axioms SimilarityDimension.Balance.joint
#print axioms SimilarityDimension.heavy_keys
#print axioms SimilarityDimension.ae_fiber_core
#print axioms SimilarityDimension.ae_fiber_sq
#print axioms SimilarityDimension.ae_fiber
#print axioms SimilarityDimension.cheap_balls
#print axioms SimilarityDimension.ae_local_small
#print axioms SimilarityDimension.ae_of_cores
#print axioms SimilarityDimension.SIFS.supported
#print axioms SimilarityDimension.SIFS.set_upper
#print axioms SimilarityDimension.SIFS.natural_free
#print axioms SimilarityDimension.SIFS.free_lists
#print axioms SimilarityDimension.SIFS.similarity_dimension
