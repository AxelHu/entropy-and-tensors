import BlockDescent.Product

/-! Simultaneous descent through the two marked labels. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
universe u v
variable {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    {W : Type v} [AddCommGroup W] {n : ℕ}
    {U : Submodule ℤ X} {V : Submodule ℤ Y}
    {K : Submodule ℤ (Fin n → X)} {L : Submodule ℤ (Fin n → Y)}


def Served (U : Submodule ℤ X) (V : Submodule ℤ Y)
    (K : Submodule ℤ (Fin n → X)) (L : Submodule ℤ (Fin n → Y)) :=
  ∀ (Z : Type u) [AddCommGroup Z] (W : Type v) [AddCommGroup W]
    (F : family (block U n) (block V n) (Z →ₗ[ℤ] W)),
    ∃ (P : ((Fin n → X) ⧸ K) →ₗ[ℤ] (Fin n → Y) →ₗ[ℤ] Z →ₗ[ℤ] W)
      (Q : ((Fin n → Y) ⧸ L) →ₗ[ℤ] Z →ₗ[ℤ] (Fin n → X) →ₗ[ℤ] W),
      ∀ x y z, F.val x y z = P (K.mkQ x) y z + Q (L.mkQ y) z x

lemma serves [Finite (X ⧸ U)] [Finite (Y ⧸ V)]
    [Finite ((Fin n → X) ⧸ K)] [Finite ((Fin n → Y) ⧸ L)]
    (hit : Detect U V (Coin (count U V)) K L) : Served.{u,v} U V K L := by
  intro Z _ W _ F
  let h : Z →ₗ[ℤ] (⊥ : Submodule ℤ Z) := 0
  have sh : Surjective h := fun _ => ⟨0,Subsingleton.elim _ _⟩
  have hl : LayerCriterion.Layers F.val K.mkQ L.mkQ h := by
    intro a x y z hx hy _
    have kx : (a : ℤ) • x ∈ K := by
      rw [←K.ker_mkQ,LinearMap.mem_ker,map_smul]; simpa using hx
    have ly : (a : ℤ) • y ∈ L := by
      rw [←L.ker_mkQ,LinearMap.mem_ker,map_smul]; simpa using hy
    have hz := LinearMap.congr_fun (test_all hit F (a:ℤ) x y kx ly) z
    simpa using hz
  obtain ⟨P,Q,R,e⟩ := (LayerCriterion.criterion F.val K.mkQ L.mkQ h
    K.mkQ_surjective L.mkQ_surjective sh).mpr hl
  refine ⟨P,Q,fun x y z => ?_⟩
  simpa [h] using e x y z

end
end BlockDescent
