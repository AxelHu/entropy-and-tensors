import CatalyticCodes.CutBasis

/-! # Testing an identity on four pure factors -/
open scoped TensorProduct
namespace CatalyticCodes.FactorCut
open ClosedStar GraphCoefficients GraphCovariance TensorCovariance SiteFactor
    BoxIntersection TensorProduct Module
noncomputable section
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (i : V) (j : G.neighborSet i)
variable {X Y : V → Type*}

variable {A B C D : Type*}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [Module ℂ A] [Module ℂ B] [Module ℂ C] [Module ℂ D]

lemma four (f : ((A ⊗[ℂ] B) ⊗[ℂ] (C ⊗[ℂ] D)) →ₗ[ℂ] ℂ)
    (g : (A ⊗[ℂ] B) →ₗ[ℂ] ℂ) (h : (C ⊗[ℂ] D) →ₗ[ℂ] ℂ)
    (e : ∀ a b c d, f ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] (c ⊗ₜ[ℂ] d)) =
      g (a ⊗ₜ[ℂ] b) * h (c ⊗ₜ[ℂ] d))
    (s : A ⊗[ℂ] B) (t : C ⊗[ℂ] D) : f (s ⊗ₜ[ℂ] t) = g s * h t := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [add_tmul,map_add,map_add,ha,hb,add_mul]
  | tmul a b =>
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add c d hc hd => rw [tmul_add,map_add,map_add,hc,hd,mul_add]
    | tmul c d => exact e a b c d

end
end CatalyticCodes.FactorCut
