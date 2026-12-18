import PlaneDiameter.UpperDistanceCert
import Lean.Elab.Tactic
import Lean.Meta.Eval

/-! The metaprogram only proposes literal distances. The resulting proof
has two independent kernel-checked decisions and the abstract proof of
the checker. No native decision axiom is used. -/

namespace PlaneDiameter.UpperKernelTactic

open Lean Meta Elab Tactic
open UpperDistanceCert UpperDistance UpperRowCheck

private def intLit (z : Int) : Expr :=
  match z with
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkNatLit n)

private def coordExpr (u : Coord) : MetaM Expr :=
  mkAppM ``Prod.mk #[intLit u.1,intLit u.2]

private unsafe def proveUpper (mvar : MVarId) : MetaM Unit := mvar.withContext do
  let target ← instantiateMVars (← mvar.getType)
  let #[_,lhs,rhs] := target.getAppArgs
    | throwError "expected a closed upperCheck equality"
  unless rhs.isConstOf ``Bool.true do
    throwError "expected the right side of the equality to be true"
  unless lhs.getAppFn.isConstOf ``upperCheck do
    throwError "expected upperCheck as the left side of the equality"
  let #[n,p,z] := lhs.getAppArgs
    | throwError "expected the three inputs of upperCheck"
  let pType ← inferType p
  let points ← evalExpr (Array Coord) pType p
  let ty ← inferType (← coordExpr (0,0))
  let literal ← mkArrayLit ty (← points.toList.mapM coordExpr)
  let gridEq ← mkDecideProof (← mkEq p literal)
  let pointList := points.toList
  let rows ← pointList.mapM fun u => mkListLit (mkConst ``Nat)
    (pointList.map fun v => mkNatLit (pointSq u v).sqrt)
  let ds ← mkListLit (mkApp (mkConst ``List [levelZero]) (mkConst ``Nat)) rows
  let check ← mkAppM ``certCheck #[n,literal,z,ds]
  let accepted ← mkDecideProof (← mkEq check (mkConst ``Bool.true))
  let literalProof ← mkAppM ``certCheck_sound #[accepted]
  let rewrite ← withLocalDeclD `x pType fun x => do
    mkLambdaFVars #[x] (← mkAppM ``upperCheck #[n,x,z])
  let equality ← mkAppM ``congrArg #[rewrite,gridEq]
  mvar.assign (← mkAppM ``Eq.trans #[equality,literalProof])

elab "certify_upper" : tactic => do
  unsafe
    liftMetaTactic fun goal => do
      proveUpper goal
      pure []

end PlaneDiameter.UpperKernelTactic
