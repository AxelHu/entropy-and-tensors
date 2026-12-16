import SparseMarkers
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/sparse-markers/Audit.lean
Only SparseMarkers and its submodules are local in this closure.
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
    if (`SparseMarkers).isPrefixOf mod then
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
      if (`SparseMarkers).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 15 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms SparseMarkers.mark_zones
#print axioms SparseMarkers.deficit_rec
#print axioms SparseMarkers.gap_aux
#print axioms SparseMarkers.del_main
#print axioms SparseMarkers.φ_lip
#print axioms SparseMarkers.contracts
#print axioms SparseMarkers.A_analytic
#print axioms SparseMarkers.B_analytic
#print axioms SparseMarkers.global_bounds
#print axioms SparseMarkers.K_invariant
#print axioms SparseMarkers.K_unique
#print axioms SparseMarkers.K_strong
#print axioms SparseMarkers.has_exit
#print axioms SparseMarkers.classify
#print axioms SparseMarkers.first_split
#print axioms SparseMarkers.feedback
#print axioms SparseMarkers.next_near
#print axioms SparseMarkers.next_far
#print axioms SparseMarkers.helper_far
#print axioms SparseMarkers.helper_res
#print axioms SparseMarkers.advance
#print axioms SparseMarkers.isolated
#print axioms SparseMarkers.read_strip
#print axioms SparseMarkers.in_ball
#print axioms SparseMarkers.annulus
#print axioms SparseMarkers.not_uniform
#print axioms SparseMarkers.lower_fails
