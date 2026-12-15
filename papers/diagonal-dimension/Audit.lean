import DiagonalDimension
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/diagonal-dimension/Audit.lean
The five local libraries below are all local modules in the import closure.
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
    if (`DiagonalDimension).isPrefixOf mod || (`PadicOverlap).isPrefixOf mod ||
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
      if (`DiagonalDimension).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 200 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms DiagonalDimension.DIFS.diagonal_dimension
#print axioms DiagonalDimension.DIFS.map_entropy
#print axioms DiagonalDimension.DIFS.natural_rate
#print axioms DiagonalDimension.DIFS.projection_rate
#print axioms DiagonalDimension.DIFS.strict_exact
#print axioms DiagonalDimension.DIFS.blocks
#print axioms DiagonalDimension.DIFS.code_limit
#print axioms DiagonalDimension.DIFS.coupling
#print axioms DiagonalDimension.DIFS.fixed_point
#print axioms DiagonalDimension.DIFS.unique
#print axioms DiagonalDimension.DIFS.local_law
#print axioms DiagonalDimension.DIFS.euclidean_dimension
#print axioms DiagonalDimension.DIFS.hausdorff_dimension
#print axioms DiagonalDimension.DIFS.free_s
#print axioms DiagonalDimension.DIFS.capped
#print axioms DiagonalDimension.DIFS.lyapunov_dimension
#print axioms DiagonalDimension.DIFS.capped_dimension
#print axioms DiagonalDimension.DIFS.nonhomogeneous
#print axioms DiagonalDimension.DIFS.nonhomogeneous_hausdorff
#print axioms DiagonalDimension.hausdorff_of_local
#print axioms DiagonalDimension.free_live
#print axioms DiagonalDimension.rapaport_nonhomogeneous
