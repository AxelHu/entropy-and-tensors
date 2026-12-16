import Anticipation
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/anticipation/Audit.lean
Only Anticipation and its submodules are local in this closure.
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
    if (`Anticipation).isPrefixOf mod then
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
      if (`Anticipation).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 18 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms Anticipation.repeated
#print axioms Anticipation.decoded
#print axioms Anticipation.free_count
#print axioms Anticipation.cylinders_lower
#print axioms Anticipation.cylinders_upper
#print axioms Anticipation.leave_cover
#print axioms Anticipation.stay_pack
#print axioms Anticipation.compact_K
#print axioms Anticipation.packing
#print axioms Anticipation.covering
#print axioms Anticipation.lower_K
#print axioms Anticipation.upper_K
#print axioms Anticipation.narrow_of_slow
#print axioms Anticipation.narrow_of_fast
#print axioms Anticipation.heavy_rate
#print axioms Anticipation.light_rate
#print axioms Anticipation.low_bound
#print axioms Anticipation.high_bound
#print axioms Anticipation.lower_strict
#print axioms Anticipation.upper_strict
#print axioms Anticipation.both_gaps
#print axioms Anticipation.nonattainment
#print axioms Anticipation.question_17_2_1
