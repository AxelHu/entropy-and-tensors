import TriangularRates
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building TriangularRates, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/triangular-rates/Audit.lean
The full local library in the dependency closure is audited below.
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
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if [`TriangularRates].any (·.isPrefixOf mod) then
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
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 8 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms TriangularRates.G.lift
#print axioms TriangularRates.G.scale_mul
#print axioms TriangularRates.G.through
#print axioms TriangularRates.G.simultaneous
#print axioms TriangularRates.G.one_dimensional
#print axioms TriangularRates.G.cross_error
#print axioms TriangularRates.G.cross_small
#print axioms TriangularRates.line_criterion
#print axioms TriangularRates.two_points
#print axioms TriangularRates.conjugacy
#print axioms TriangularRates.uniform_frame
#print axioms TriangularRates.guard_robust
#print axioms TriangularRates.score_le
#print axioms TriangularRates.certificate
#print axioms TriangularRates.root_bound
#print axioms TriangularRates.two_grid
#print axioms TriangularRates.rate_reduction
#print axioms TriangularRates.free_reduction
