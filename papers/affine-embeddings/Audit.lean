import AffineEmbeddings
import Lean.Util.CollectAxioms

/-! Standalone audit, outside the proof imports.
After building the library, run from the repository root:
  lake env lean -t0 -DwarningAsError=true papers/affine-embeddings/Audit.lean
Both local libraries in the dependency closure are audited below.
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
    if (`AdditiveGrowth).isPrefixOf mod || (`AffineEmbeddings).isPrefixOf mod then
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
  unless m == 88 do throwError "unexpected count: {m}"
  logInfo m!"AXIOM_AUDIT_PASS {m} modules / {k} declarations / {ts} proof constants; {audit.axioms}"

#print axioms AffineEmbeddings.affine_image
#print axioms AffineEmbeddings.log_cone
#print axioms AffineEmbeddings.binary
#print axioms AffineEmbeddings.subattractor
#print axioms AffineEmbeddings.binary_block
#print axioms AffineEmbeddings.RationalCone.direction
#print axioms AffineEmbeddings.RationalCone.hit
#print axioms AffineEmbeddings.Model.rigidity
#print axioms AffineEmbeddings.Model.Price.recur
#print axioms AffineEmbeddings.Model.Price.total
#print axioms AffineEmbeddings.Model.Price.pay
#print axioms AffineEmbeddings.Model.Plan.reuse
#print axioms AffineEmbeddings.Model.sweeping
#print axioms AffineEmbeddings.Model.capacity_linear
#print axioms AffineEmbeddings.Model.slide
#print axioms AffineEmbeddings.Model.bad_rare
#print axioms AffineEmbeddings.Model.escape
#print axioms AffineEmbeddings.no_invariant_flat
#print axioms AffineEmbeddings.Model.has_branch
#print axioms AffineEmbeddings.Model.start
#print axioms AdditiveGrowth.uniform_many
#print axioms AdditiveGrowth.chainBound.avoids
