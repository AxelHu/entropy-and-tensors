import LayerCriterion.Layers

/-! The projection after one generator is deleted is linear only modulo
the annihilator. Its pullback along a layer-admissible map is multilinear. -/
namespace LayerCriterion
open Submodule Finset
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}

variable {ι D C W : Type*} [AddCommGroup D] [Module R D] [AddCommGroup C] [Module R C]
    [AddCommGroup W] [Module R W]
    {f : D →ₗ[R] C} {T : MultilinearMap R (fun _ : ι => D) W}
variable (L : Lift R C) (s : R) (v : D)

def cutSlot [DecidableEq ι] (f : D →ₗ[R] C) (S : Finset ι) (i : ι) (x : D) :=
  if i ∈ S then s • x - L.val (f x) • v else s • x

lemma substitute [DecidableEq ι] (hT : Layer (fun _ => f) T) (S : Finset ι) :
    ∃ P : MultilinearMap R (fun _ : ι => D) W, ∀ x, P x = T (fun i => cutSlot L s v f S i (x i)) := by
  let p := cutSlot L s v f S
  let M := fun (x : ι → D) => T fun i => p i (x i)
  have ev [DecidableEq ι] (x : ι → D) (i : ι) (u : D) :
      M (Function.update x i u) =
      T (Function.update (fun j => p j (x j)) i (p i u)) := by
    exact congrArg T (funext (Function.apply_update p x i u))
  refine ⟨⟨M,?_,?_⟩,fun x => rfl⟩
  · intro de x i a b
    let y := fun j => p j (x j)
    rw [ev,ev,ev]
    change T (Function.update y i (p i (a+b))) =
      T (Function.update y i (p i a)) + T (Function.update y i (p i b))
    unfold p cutSlot
    split
    · rw [T.map_update_sub,T.map_update_sub,T.map_update_sub,smul_add, T.map_update_add,
        map_add, T.map_update_smul _ _ (L.val _), T.map_update_smul _ _ (L.val _),
        T.map_update_smul _ _ (L.val _),layer_ann hT _ (L.add (f a) (f b)),add_smul]
      abel
    · rw [smul_add,T.map_update_add]
  · intro de x i r a
    let y := fun j => p j (x j)
    rw [ev,ev]
    change T (Function.update y i (p i (r • a))) =
      r • T (Function.update y i (p i a))
    unfold p cutSlot
    split
    · rw [T.map_update_sub,T.map_update_sub,smul_comm s r, T.map_update_smul _ _ r,
        map_smul, T.map_update_smul _ _ (L.val _), T.map_update_smul _ _ (L.val _),
        layer_ann hT _ (L.smul r (f a)),mul_smul,smul_sub]
    · rw [smul_comm s r,T.map_update_smul]

end
end LayerCriterion
