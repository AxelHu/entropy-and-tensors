import ValuedHulls.Large
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Valuation.Basic

/-! A one-variable perturbation makes a simultaneous block determinant nonzero,
without assuming distinct or independent original vectors. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

open Polynomial

variable {B I K : Type*} [Fintype B] [Fintype I] [DecidableEq B] [DecidableEq I]
  [Field K]

abbrev Pos (B I : Type*) := Option (B × I)

def deform (v : Pos B I → I → K) (a : Pos B I) (i : I) : K[X] :=
  C (v a i) + match a with
  | none => 0
  | some j => if i = j.2 then X else 0

omit [Fintype B] [Fintype I] [DecidableEq B] in
@[simp] lemma deform_zero (v : Pos B I → I → K) (a : Pos B I) (i : I) :
    (deform v a i).coeff 0 = v a i := by
  cases a <;> simp [deform]
  split <;> simp

def batch {R : Type*} (V : Pos B I → I → R) (π : Equiv.Perm (Pos B I))
    (x : B × I) := V (π (some x))

def score (V : Pos B I → I → K[X]) (π : Equiv.Perm (Pos B I)) (σ : B × I → B) :=
  volume (paint (batch V π) σ)

lemma start (v : Pos B I → I → K) :
    score (deform v) (Equiv.refl _) Prod.fst ≠ 0 := by
  let M := array (paint (batch v (Equiv.refl _)) Prod.fst)
  have h : array (paint (batch (deform v) (Equiv.refl _)) Prod.fst) =
      (-M).charmatrix := by
    ext i j
    by_cases e : i = j
    · subst j
      rw [Matrix.charmatrix_apply_eq]
      simp [M,paint,batch,tag,deform,add_comm]
    rw [Matrix.charmatrix_apply_ne _ _ _ e]
    by_cases hc : i.1 = j.1
    · have hi : i.2 ≠ j.2 := fun eq => e (Prod.ext hc eq)
      simp [M,paint,batch,tag,deform,hc,hi]
    simp [M,paint,tag,hc]
  rw [score,volume,h]
  exact (-M).charpoly_monic.ne_zero

end ValuedHulls
