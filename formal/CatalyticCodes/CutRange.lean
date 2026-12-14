import CatalyticCodes.CutProduct
import CatalyticCodes.CutSlice

/-! # Regrouping product column spans -/
open scoped TensorProduct
namespace CatalyticCodes.FactorCut
open ClosedStar GraphCoefficients GraphCovariance TensorCovariance SiteFactor
    BoxIntersection TensorProduct Module
noncomputable section
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (i : V) (j : G.neighborSet i)
variable {X Y : V → Type*}
variable [∀ j, Fintype (G.neighborSet j)] [Fintype (Exterior G i)]
  [∀ k, Fintype (X k)] [∀ k, Fintype (Y k)]
  [∀ k, DecidableEq (X k)] [∀ k, DecidableEq (Y k)]


omit [∀ k, DecidableEq (X k)] [∀ k, DecidableEq (Y k)] in
theorem grouped_cut (U : Words X → ℂ) (W : Words Y → ℂ) :
    (cut G i j (group U W)).comp (grouped (joinExt G i (X:=X) (Y:=Y))).toLinearMap =
      (TensorProduct.congr (binary (X j.val) (Y j.val))
        (grouped (joinTail G i j (X:=X) (Y:=Y)))).toLinearMap.comp
          (grouping.toLinearMap.comp (TensorProduct.map (cut G i j U) (cut G i j W))) := by
  apply TensorProduct.ext'
  intro a b
  apply (rows G i j (Both X Y)).injective
  funext u
  obtain ⟨⟨w,v⟩,rfl⟩ := (joins G i (X:=X) (Y:=Y)).surjective u
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,TensorProduct.map_tmul,
    cut_apply,rows_group,flatten_mul]

omit [∀ k, DecidableEq (X k)] [∀ k, DecidableEq (Y k)] in
theorem grouped_range (U : Words X → ℂ) (W : Words Y → ℂ) :
    (cut G i j (group U W)).range =
      ((Box (cut G i j U).range (cut G i j W).range).map grouping.toLinearMap).map
        (TensorProduct.congr (binary (X j.val) (Y j.val))
          (grouped (joinTail G i j (X:=X) (Y:=Y)))).toLinearMap := by
  have e := congrArg LinearMap.range (grouped_cut G i j U W)
  rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr (grouped _).surjective,
    Submodule.map_top,LinearMap.range_comp,LinearMap.range_comp,TensorProduct.range_map,
    ← TensorProduct.range_mapIncl] at e
  exact e

end
end CatalyticCodes.FactorCut
