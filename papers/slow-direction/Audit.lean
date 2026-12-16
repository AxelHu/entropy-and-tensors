import SlowDirection
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building SlowDirection, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/slow-direction/Audit.lean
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
    if [`SlowDirection].any (·.isPrefixOf mod) then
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

#print axioms SlowDirection.escape_pair
#print axioms SlowDirection.determinant_test
#print axioms SlowDirection.short_triangle
#print axioms SlowDirection.Map.mul_eval
#print axioms SlowDirection.Map.t_mul
#print axioms SlowDirection.Map.A_mul
#print axioms SlowDirection.Map.B_mul
#print axioms SlowDirection.Map.local_step
#print axioms SlowDirection.Map.transport
#print axioms SlowDirection.Map.old_coeff
#print axioms SlowDirection.Map.new_coeff
#print axioms SlowDirection.Map.join
#print axioms SlowDirection.Map.D_mul
#print axioms SlowDirection.Map.next_mul
#print axioms SlowDirection.Map.freeze
#print axioms SlowDirection.changes_x
#print axioms SlowDirection.weighted_identity
#print axioms SlowDirection.weighted_cap
#print axioms SlowDirection.ordered_cap
#print axioms SlowDirection.probe_pair
#print axioms SlowDirection.lower_probe
#print axioms SlowDirection.separated_probes
