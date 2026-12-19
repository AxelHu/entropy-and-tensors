import PrefixColours
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/prefix-colours/Audit.lean
Only PrefixColours and its submodules are local in this closure.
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
    if (`PrefixColours).isPrefixOf mod then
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
      if (`PrefixColours).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 17 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms PrefixColours.upper
#print axioms PrefixColours.lower
#print axioms PrefixColours.density
#print axioms PrefixColours.annular_bound
#print axioms PrefixColours.partial_budget
#print axioms PrefixColours.prefix_budget
#print axioms PrefixColours.price_total
#print axioms PrefixColours.weight_sum
#print axioms PrefixColours.row_price
#print axioms PrefixColours.colour_cancel
#print axioms PrefixColours.colour_row
#print axioms PrefixColours.colour_bound

#print axioms PrefixColours.Expectation.expected_budget
#print axioms PrefixColours.Expectation.random_arbitrarily_large
#print axioms PrefixColours.Stability.stability_ratio_eventual
#print axioms PrefixColours.Bilinear.projected_deficit
#print axioms PrefixColours.Bilinear.prune_lines
#print axioms PrefixColours.Bilinear.finite_flag
#print axioms PrefixColours.Bilinear.uniform_fraction
#print axioms PrefixColours.Bilinear.eventual_fraction
#print axioms PrefixColours.PriceSlack.bounded_prefix_slack
#print axioms PrefixColours.PriceSlack.exceptions
#print axioms PrefixColours.PriceSlack.weighted_failure
#print axioms PrefixColours.PriceSlack.birth_stability
