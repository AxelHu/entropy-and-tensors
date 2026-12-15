import CriticalSlices
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/critical-slices/Audit.lean
The ten local libraries below are all local modules in the import closure.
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
    if (`CriticalSlices).isPrefixOf mod || (`FixedSlices).isPrefixOf mod || (`SimilaritySlices).isPrefixOf mod || (`SimilarityDimension).isPrefixOf mod || (`SimilarityOverlap).isPrefixOf mod ||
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
      if (`CriticalSlices).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 585 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms FixedSlices.critical_slices
#print axioms FixedSlices.canonical
#print axioms FixedSlices.Gap.absolute
#print axioms FixedSlices.Gap.rotate
#print axioms FixedSlices.Carrier.absolute
#print axioms FixedSlices.Forest.recover
#print axioms FixedSlices.Forest.branches
#print axioms FixedSlices.Forest.code
#print axioms FixedSlices.Menu.stage
#print axioms FixedSlices.Menu.sprout
#print axioms FixedSlices.frames_for
#print axioms FixedSlices.Frames.prune
#print axioms FixedSlices.grow_tube
#print axioms FixedSlices.projection_thin
#print axioms FixedSlices.shadow_nest
#print axioms FixedSlices.shadow_lift
#print axioms FixedSlices.stratum
#print axioms FixedSlices.Flat.minimal
#print axioms FixedSlices.Stripe.bad_small
#print axioms FixedSlices.Stripe.good_upper
#print axioms FixedSlices.Flat.budget
#print axioms FixedSlices.Grid.charge
#print axioms FixedSlices.Stripe.crossing
#print axioms FixedSlices.Gap.gain
#print axioms FixedSlices.rich
#print axioms FixedSlices.rigid
#print axioms FixedSlices.Prices.universal_kernel
