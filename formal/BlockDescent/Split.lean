import BlockDescent.Channels

/-! The bilinear case, by specializing a free third input. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
universe u v
variable {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    {W : Type v} [AddCommGroup W] {n : ℕ}
    {U : Submodule ℤ X} {V : Submodule ℤ Y}
    {K : Submodule ℤ (Fin n → X)} {L : Submodule ℤ (Fin n → Y)}


def Split (U : Submodule ℤ X) (V : Submodule ℤ Y)
    (K : Submodule ℤ (Fin n → X)) (L : Submodule ℤ (Fin n → Y)) :=
  ∀ (W : Type v) [AddCommGroup W] (F : family (block U n) (block V n) W),
    ∃ (P : ((Fin n → X) ⧸ K) →ₗ[ℤ] (Fin n → Y) →ₗ[ℤ] W)
      (Q : ((Fin n → Y) ⧸ L) →ₗ[ℤ] (Fin n → X) →ₗ[ℤ] W),
      ∀ x y, F.val x y = P (K.mkQ x) y + Q (L.mkQ y) x

theorem Served.split (h : Served.{u,v} U V K L) : Split.{u,v} U V K L := by
  intro W _ F
  let E : W →ₗ[ℤ] ULift.{u} ℤ →ₗ[ℤ] W :=
    ((LinearMap.lsmul ℤ W).comp ULift.moduleEquiv.toLinearMap).flip
  let F' : family (block U n) (block V n) (ULift.{u} ℤ →ₗ[ℤ] W) :=
    ⟨{ toFun := fun x => E.comp (F.val x)
       map_add' := by intros; ext; simp
       map_smul' := by intros; ext; simp },
     fun x hx y hy => by
       change E (F.val x y) = 0
       rw [F.property x hx y hy,map_zero]⟩
  obtain ⟨P,Q,e⟩ := h _ _ F'
  let z : ULift.{u} ℤ := ⟨1⟩
  refine ⟨{ toFun := fun x => (P x).flip z
            map_add' := by intros; ext; simp
            map_smul' := by intros; ext; simp },
          Q.flip z,fun x y => ?_⟩
  have hz : (1:ℤ) • F.val x y = _ := e x y z
  rw [one_smul] at hz
  exact hz

end
end BlockDescent
