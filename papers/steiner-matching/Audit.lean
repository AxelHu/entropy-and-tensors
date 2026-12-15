import SteinerMatching
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/steiner-matching/Audit.lean
Only SteinerMatching and its submodules are local in this closure.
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
    if (`SteinerMatching).isPrefixOf mod then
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
      if (`SteinerMatching).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 56 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms SteinerMatching.steiner_matching
#print axioms SteinerMatching.factor_sharp
#print axioms SteinerMatching.equality
#print axioms SteinerMatching.Dual.certificate
#print axioms SteinerMatching.Dual.optimal
#print axioms SteinerMatching.Dual.Opt.nonnegative
#print axioms SteinerMatching.Dual.Opt.lower
#print axioms SteinerMatching.Dual.Opt.triple
#print axioms SteinerMatching.Small.grid_eq
#print axioms SteinerMatching.Small.no_tree
#print axioms SteinerMatching.no_triple
#print axioms SteinerMatching.Table.forbid
#print axioms SteinerMatching.Table.payment
#print axioms SteinerMatching.Table.weak_bound
#print axioms SteinerMatching.Table.no_blossoms
#print axioms SteinerMatching.Table.euclidean
#print axioms SteinerMatching.trace_rank
#print axioms SteinerMatching.centered_first
#print axioms SteinerMatching.exact_second
#print axioms SteinerMatching.balance
#print axioms SteinerMatching.negative_type
#print axioms SteinerMatching.Table.angular
#print axioms SteinerMatching.Table.equal
#print axioms SteinerMatching.centered_simplex
#print axioms SteinerMatching.balanced
#print axioms SteinerMatching.balanced_back
#print axioms SteinerMatching.rigid_positive
#print axioms SteinerMatching.regular_lower
