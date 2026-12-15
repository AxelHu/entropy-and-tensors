import WeakEmbeddings
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building WeakEmbeddings, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/weak-embeddings/Audit.lean
The three local libraries in the dependency closure are audited below.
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
    if (`WeakEmbeddings).isPrefixOf mod || (`AdditiveGrowth).isPrefixOf mod || (`AffineEmbeddings).isPrefixOf mod then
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
  unless m == 182 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms WeakEmbeddings.affine_image
#print axioms WeakEmbeddings.log_cone
#print axioms WeakEmbeddings.binary
#print axioms WeakEmbeddings.noSegment_iff_binary
#print axioms WeakEmbeddings.segment_obstruction
#print axioms WeakEmbeddings.noSegment_of_totallyDisconnected
#print axioms WeakEmbeddings.Clusters.avoids
#print axioms WeakEmbeddings.WeakSeparation.clusters
#print axioms WeakEmbeddings.OpenCondition.clusters
#print axioms WeakEmbeddings.raw_tests
#print axioms WeakEmbeddings.raw_clusters
#print axioms WeakEmbeddings.World.no_growth
#print axioms WeakEmbeddings.World.improve
#print axioms WeakEmbeddings.World.surplus
#print axioms WeakEmbeddings.World.Book.ledger
#print axioms WeakEmbeddings.World.Book.sweep
#print axioms WeakEmbeddings.World.Book.charge
#print axioms WeakEmbeddings.World.Book.realize
#print axioms WeakEmbeddings.World.Book.joint
#print axioms WeakEmbeddings.World.Book.harvest
#print axioms WeakEmbeddings.World.choose_jump
#print axioms WeakEmbeddings.World.bad_rare
#print axioms WeakEmbeddings.World.Growth.select
#print axioms WeakEmbeddings.ready_deficit
#print axioms WeakEmbeddings.World.start
#print axioms WeakEmbeddings.World.base
#print axioms AdditiveGrowth.uniform_many
#print axioms AffineEmbeddings.RationalCone.direction
#print axioms AffineEmbeddings.binary_block
