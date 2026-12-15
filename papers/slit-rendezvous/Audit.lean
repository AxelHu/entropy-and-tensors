import SlitRendezvous
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/slit-rendezvous/Audit.lean
Only SlitRendezvous and its submodules are local in this closure.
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
    if (`SlitRendezvous).isPrefixOf mod then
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
      if (`SlitRendezvous).isPrefixOf mod then
        own := own+n
        ownTs := ownTs+t
  for a in audit.axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "extra axiom {a}"
  unless m == 21 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants, paper {own} declarations / {ownTs} proof constants; {audit.axioms}"

#print axioms SlitRendezvous.attained
#print axioms SlitRendezvous.contacts
#print axioms SlitRendezvous.equilibrium
#print axioms SlitRendezvous.strict_slit
#print axioms SlitRendezvous.ContactVertices.bound
#print axioms SlitRendezvous.Regular.bound
#print axioms SlitRendezvous.Recovery.central_bound
#print axioms SlitRendezvous.Recovery.endpoint_bound
#print axioms SlitRendezvous.Scale.table
#print axioms SlitRendezvous.Scale.contract
#print axioms SlitRendezvous.Recovery.zero
#print axioms SlitRendezvous.force_six
#print axioms SlitRendezvous.slit
#print axioms SlitRendezvous.back_min_pos
#print axioms SlitRendezvous.contact_split
#print axioms SlitRendezvous.back_max_zero
#print axioms SlitRendezvous.back_max_neg
#print axioms SlitRendezvous.ArcPair.saddle
#print axioms SlitRendezvous.ArcPair.level
#print axioms SlitRendezvous.first_face_neg
#print axioms SlitRendezvous.first_face_pos
#print axioms SlitRendezvous.second_face_neg
#print axioms SlitRendezvous.second_face_pos
#print axioms SlitRendezvous.arc_slit
