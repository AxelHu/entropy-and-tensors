import CatalyticCodes.FourPure

/-! # Product columns and regrouping the two site legs -/
open scoped TensorProduct
namespace CatalyticCodes.FactorCut
open ClosedStar GraphCoefficients GraphCovariance TensorCovariance SiteFactor
    BoxIntersection TensorProduct Module
noncomputable section
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (i : V) (j : G.neighborSet i)
variable {X Y : V → Type*}


abbrev Both (X Y : V → Type*) := fun v => X v × Y v

def joins : StarWords G X i × StarWords G Y i ≃ StarWords G (Both X Y) i where
  toFun w := ((w.1.1,w.2.1),fun k => (w.1.2 k,w.2.2 k))
  invFun w := ((w.1.1,fun k => (w.2 k).1),(w.1.2,fun k => (w.2 k).2))
  left_inv _ := rfl
  right_inv _ := rfl

def joinExt : ExteriorWords G X i × ExteriorWords G Y i ≃ ExteriorWords G (Both X Y) i where
  toFun w := fun k => (w.1 k,w.2 k)
  invFun w := (fun k => (w k).1,fun k => (w k).2)
  left_inv _ := rfl
  right_inv _ := rfl

def joinTail : Tail G i j X × Tail G i j Y ≃ Tail G i j (Both X Y) where
  toFun w := ((w.1.1,w.2.1),fun k => (w.1.2 k,w.2.2 k))
  invFun w := ((w.1.1,fun k => (w.2 k).1),(w.1.2,fun k => (w.2 k).2))
  left_inv _ := rfl
  right_inv _ := rfl

omit [DecidableEq V] in
lemma flatten_group (U : Words X → ℂ) (W : Words Y → ℂ)
    (w : StarWords G X i) (v : StarWords G Y i)
    (a : ExteriorWords G X i) (b : ExteriorWords G Y i) :
    flatten G i (group U W) (joins G i (w,v)) (joinExt G i (a,b)) =
      flatten G i U w a * flatten G i W v b := by
  change U _ * W _ = U _ * W _
  congr 2
  · apply (starCoordinates G X i).injective
    simp [starCoordinates,joins,joinExt]
  · apply (starCoordinates G Y i).injective
    simp [starCoordinates,joins,joinExt]

variable [∀ j, Fintype (G.neighborSet j)] [Fintype (Exterior G i)]
  [∀ k, Fintype (X k)] [∀ k, Fintype (Y k)]
  [∀ k, DecidableEq (X k)] [∀ k, DecidableEq (Y k)]

def grouped {P Q R : Type*} [Fintype P] [Fintype Q] (e : P × Q ≃ R) :=
  (binary P Q).trans (LinearEquiv.funCongrLeft ℂ ℂ e.symm)

lemma grouped_apply {P Q R : Type*} [Fintype P] [Fintype Q] (e : P × Q ≃ R)
    (f : P → ℂ) (g : Q → ℂ) (p : P) (q : Q) :
    grouped e (f ⊗ₜ[ℂ] g) (e (p,q)) = f p * g q := by
  change binary P Q _ (e.symm (e (p,q))) = _
  rw [Equiv.symm_apply_apply,binary_tmul]

omit [∀ j, Fintype (G.neighborSet j)] [∀ k, DecidableEq (X k)] [∀ k, DecidableEq (Y k)] in
theorem flatten_mul (U : Words X → ℂ) (W : Words Y → ℂ)
    (a : ExteriorWords G X i → ℂ) (b : ExteriorWords G Y i → ℂ)
    (w : StarWords G X i) (v : StarWords G Y i) :
    (flatten G i (group U W)).mulVec (grouped (joinExt G i) (a ⊗ₜ[ℂ] b))
      (joins G i (w,v)) =
      (flatten G i U).mulVec a w * (flatten G i W).mulVec b v := by
  simp only [Matrix.mulVec,dotProduct]
  rw [← Equiv.sum_comp (joinExt G i),Fintype.sum_prod_type,Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [grouped_apply,flatten_group]
  ring

omit [Fintype (Exterior G i)] [∀ k, DecidableEq (X k)] [∀ k, DecidableEq (Y k)] in
theorem rows_group
    (s : (X j.val → ℂ) ⊗[ℂ] (Tail G i j X → ℂ))
    (t : (Y j.val → ℂ) ⊗[ℂ] (Tail G i j Y → ℂ))
    (w : StarWords G X i) (v : StarWords G Y i) :
    rows G i j (Both X Y)
      (TensorProduct.congr (binary _ _) (grouped (joinTail G i j))
        (grouping (s ⊗ₜ[ℂ] t))) (joins G i (w,v)) =
      rows G i j X s w * rows G i j Y t v := by
  refine four ((LinearMap.proj (joins G i (w,v))).comp ((rows G i j (Both X Y)).toLinearMap.comp
      ((TensorProduct.congr (binary _ _) (grouped (joinTail G i j))).toLinearMap.comp
        grouping.toLinearMap))) ((LinearMap.proj w).comp (rows G i j X).toLinearMap)
        ((LinearMap.proj v).comp (rows G i j Y).toLinearMap) ?_ s t
  intro f g h k
  simp only [LinearMap.comp_apply,LinearMap.proj_apply,LinearEquiv.coe_coe,grouping,
    tensorTensorTensorComm_tmul,congr_tmul,rows_apply,binary_tmul]
  have e : (parts G i j (Both X Y) (joins G i (w,v))).2 =
      joinTail G i j ((parts G i j X w).2,(parts G i j Y v).2) := rfl
  rw [e,grouped_apply]
  exact mul_mul_mul_comm _ _ _ _

end
end CatalyticCodes.FactorCut
