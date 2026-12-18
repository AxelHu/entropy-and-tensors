import SidonLog
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/sidon-log/Audit.lean
Only SidonLog and its submodules are local in this closure.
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
    if (`SidonLog).isPrefixOf mod then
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
      if (`SidonLog).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 8 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms SidonLog.markov
#print axioms SidonLog.select_shift
#print axioms SidonLog.two_thresholds

#print axioms SidonLog.Global.select_all
#print axioms SidonLog.Global.Data.choose_global
#print axioms SidonLog.Delete.infinite_after_deleting
#print axioms SidonLog.TwoAdic.order_five
#print axioms SidonLog.TwoAdic.exists_unique_log
#print axioms SidonLog.TwoAdic.reduction
#print axioms SidonLog.TwoAdic.log_odd

#print axioms SidonLog.LevelTests.same_level
#print axioms SidonLog.LevelTests.marker_upper
#print axioms SidonLog.LevelTests.five_to_one
#print axioms SidonLog.LevelTests.earlier_two_lt
#print axioms SidonLog.LevelTests.tagged_representative
#print axioms SidonLog.LevelTests.level_congruence
#print axioms SidonLog.LevelTests.shifted_congruence
#print axioms SidonLog.Candidates.candidate_of_collision
#print axioms SidonLog.Candidates.candidate_threshold
#print axioms SidonLog.Candidates.markerKey_eq_iff
#print axioms SidonLog.Candidates.index_injective
#print axioms SidonLog.Candidates.shallow_key
#print axioms SidonLog.Growth.count_encoded
#print axioms SidonLog.Growth.logPrice_zero
#print axioms SidonLog.Growth.logPrice_one
