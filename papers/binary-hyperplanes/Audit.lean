import BinaryHyperplanes
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/binary-hyperplanes/Audit.lean
Only BinaryHyperplanes and its submodules are local in this closure.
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
    if (`BinaryHyperplanes).isPrefixOf mod then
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
      if (`BinaryHyperplanes).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 25 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms BinaryHyperplanes.parity
#print axioms BinaryHyperplanes.terms
#print axioms BinaryHyperplanes.vanish
#print axioms BinaryHyperplanes.reduce
#print axioms BinaryHyperplanes.moment
#print axioms BinaryHyperplanes.gram
#print axioms BinaryHyperplanes.restricted_thin
#print axioms BinaryHyperplanes.singular
#print axioms BinaryHyperplanes.Parameter.count
#print axioms BinaryHyperplanes.intrinsic
#print axioms BinaryHyperplanes.dimension_cap
#print axioms BinaryHyperplanes.intrinsic_bounds
#print axioms BinaryHyperplanes.hyperplane_bounds
#print axioms BinaryHyperplanes.cover
#print axioms BinaryHyperplanes.obstruction
#print axioms BinaryHyperplanes.example_three

#print axioms BinaryHyperplanes.Reconstruction.pivot_bijective
#print axioms BinaryHyperplanes.Reconstruction.test_is_component
#print axioms BinaryHyperplanes.Reconstruction.reconstruct

#print axioms BinaryHyperplanes.FourCells.four_cell_counts
#print axioms BinaryHyperplanes.FourCells.all_prescribed_bits

#print axioms BinaryHyperplanes.Syndrome.reed_muller_iff_zero_syndrome
#print axioms BinaryHyperplanes.Syndrome.same_syndrome_iff
#print axioms BinaryHyperplanes.Syndrome.simplex_moments
#print axioms BinaryHyperplanes.DeterminantSyndrome.determinant_even
#print axioms BinaryHyperplanes.DeterminantSyndrome.determinant_second_moment
#print axioms BinaryHyperplanes.DeterminantSyndrome.determinant_transverse_from_coordinates
#print axioms BinaryHyperplanes.Syndrome.even_weight_lower
#print axioms BinaryHyperplanes.Syndrome.simplex_injective
#print axioms BinaryHyperplanes.Alternating.rank_cut
#print axioms BinaryHyperplanes.Alternating.simplex_gram
#print axioms BinaryHyperplanes.Syndrome.exact_distance
#print axioms BinaryHyperplanes.ExactDistance.determinant_distance
#print axioms BinaryHyperplanes.ExactDistance.intrinsic_distance
#print axioms BinaryHyperplanes.ExactDistance.restricted_distance
