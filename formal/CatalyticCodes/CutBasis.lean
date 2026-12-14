import CatalyticCodes.GraphCovariance
import CatalyticCodes.SiteFactor
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # A distinguished leg of a closed-star flattening

Rows are split as the letter at one neighbour, and the tuple of all
other interior letters. This identifies the column span with a subspace
of a binary tensor product, equivariantly for arbitrary endomorphisms
of the distinguished leg.
-/
open scoped TensorProduct
namespace CatalyticCodes.FactorCut
open ClosedStar GraphCoefficients GraphCovariance TensorCovariance SiteFactor
    BoxIntersection TensorProduct Module
noncomputable section
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (i : V) (j : G.neighborSet i)
variable {X Y : V → Type*}

def binary (P Q : Type*) [Fintype P] [Fintype Q] :
    ((P → ℂ) ⊗[ℂ] (Q → ℂ)) ≃ₗ[ℂ] ((P × Q) → ℂ) :=
  ((Pi.basisFun ℂ P).tensorProduct (Pi.basisFun ℂ Q)).equivFun

@[simp] lemma binary_tmul {P Q : Type*} [Fintype P] [Fintype Q] (f : P → ℂ) (g : Q → ℂ)
    (a : P × Q) : binary P Q (f ⊗ₜ[ℂ] g) a = f a.1 * g a.2 := by
  cases a
  simp [binary,Basis.equivFun_apply,Basis.tensorProduct_repr_tmul_apply,mul_comm]

def group (U : Words X → ℂ) (W : Words Y → ℂ) :
    Words (fun v => X v × Y v) → ℂ :=
  fun w => U (fun k => (w k).1) * W (fun k => (w k).2)

abbrev Tail (A : V → Type*) :=
  A i × ((k : {k : G.neighborSet i // k ≠ j}) → A k.val.val)

def parts (A : V → Type*) : StarWords G A i ≃ A j.val × Tail G i j A where
  toFun w := ⟨w.2 j,w.1,fun k => w.2 k.val⟩
  invFun w := ⟨w.2.1,(Equiv.piSplitAt j (fun k => A k.val)).symm (w.1,w.2.2)⟩
  left_inv w := by
    change (w.1,(Equiv.piSplitAt j (fun k => A k.val)).symm
      ((Equiv.piSplitAt j (fun k => A k.val)) w.2)) = w
    rw [Equiv.symm_apply_apply]
  right_inv w := by
    rcases w with ⟨a,b,f⟩
    let e := Equiv.piSplitAt j (fun k => A k.val)
    have h := e.apply_symm_apply (a,f)
    exact congrArg (fun z => (z.1,b,z.2)) h

variable [∀ j, Fintype (G.neighborSet j)] [Fintype (Exterior G i)]
  [∀ k, Fintype (X k)] [∀ k, Fintype (Y k)]
  [∀ k, DecidableEq (X k)] [∀ k, DecidableEq (Y k)]

def rows (A : V → Type*) [∀ i, Fintype (A i)] :
    ((A j.val → ℂ) ⊗[ℂ] (Tail G i j A → ℂ)) ≃ₗ[ℂ] (StarWords G A i → ℂ) :=
  (binary _ _).trans (LinearEquiv.funCongrLeft ℂ ℂ (parts G i j A))

omit [Fintype (Exterior G i)] [∀ k, DecidableEq (X k)] in
theorem rows_apply (t : (X j.val → ℂ) ⊗[ℂ] (Tail G i j X → ℂ)) (w : StarWords G X i) :
    rows G i j X t w = binary _ _ t (parts G i j X w) := rfl

omit [Fintype (Exterior G i)] in
theorem rows_act (A : Module.End ℂ (X j.val → ℂ))
    (t : (X j.val → ℂ) ⊗[ℂ] (Tail G i j X → ℂ)) :
    rows G i j X (act _ A t) =
      (atNeighbour G i j A.toMatrix').mulVec (rows G i j X t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t u ht hu => rw [map_add,map_add,ht,hu,map_add,Matrix.mulVec_add]
  | tmul x y =>
    rw [atNeighbour_mulVec]
    funext w
    rw [rows_apply]
    simp only [act,map_tmul,LinearMap.id_apply,binary_tmul,actAt,rows_apply]
    have e (d : DecidableEq (G.neighborSet i)) (z : X j.val) :
        parts G i j X (w.1, @Function.update _ (fun k : G.neighborSet i => X k.val) d w.2 j z) =
        (z,(parts G i j X w).2) := by
      rw [Subsingleton.elim d (inferInstance : DecidableEq (G.neighborSet i))]
      change (Function.update w.2 j z j,w.1,fun k : {k : G.neighborSet i // k ≠ j} => Function.update w.2 j z k.val) = _
      rw [Function.update_self]
      congr 2
      funext k
      exact Function.update_of_ne k.property _ _
    simp only [e,← mul_assoc,← Finset.sum_mul]
    exact congrArg (· * y (parts G i j X w).2)
      (congrFun (LinearMap.toMatrix'_mulVec A x).symm (w.2 j))

end
end CatalyticCodes.FactorCut
