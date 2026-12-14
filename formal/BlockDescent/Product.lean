import BlockDescent.Assemble

/-! The same labels test every map on the entire power, with arbitrary codomain. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
universe u v
variable {X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
    {W : Type v} [AddCommGroup W] {n : ℕ}
    {U : Submodule ℤ X} {V : Submodule ℤ Y}
    {K : Submodule ℤ (Fin n → X)} {L : Submodule ℤ (Fin n → Y)}

lemma in_block (i : Fin n) {x : X} (hx : x ∈ U) : Pi.single i x ∈ block U n := by
  rw [block_iff]
  intro j
  rw [Pi.single_apply]
  split
  · exact hx
  · exact U.zero_mem

def entry (F : family (block U n) (block V n) W) (i j : Fin n) :
    family U V W :=
  ⟨F.val.compl₁₂ (LinearMap.single ℤ (fun _ => X) i) (LinearMap.single ℤ (fun _ => Y) j),
    fun _ hx _ hy => F.property _ (in_block i hx) _ (in_block j hy)⟩

lemma expand (F : family (block U n) (block V n) W) (x : Fin n → X) (y : Fin n → Y) :
    F.val x y = ∑ i, ∑ j, (entry F i j).val (x i) (y j) := by
  calc
    F.val x y = F.val (∑ i, Pi.single i (x i)) (∑ j, Pi.single j (y j)) := by
      rw [Finset.univ_sum_single,Finset.univ_sum_single]
    _ = _ := by
      rw [map_sum F.val,LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ => map_sum _ _ _

theorem test_all [Finite (X ⧸ U)] [Finite (Y ⧸ V)]
    (hit : Detect U V (Coin (count U V)) K L) (F : family (block U n) (block V n) W)
    (a : ℤ) (x : Fin n → X) (y : Fin n → Y) (hx : a • x ∈ K) (hy : a • y ∈ L) :
    a • F.val x y = 0 := by
  rw [expand,Finset.smul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Finset.smul_sum]
  exact Finset.sum_eq_zero fun j _ => separate a (x i) (y j)
    (fun g => hit a x y hx hy g i j) (entry F i j)

end
end BlockDescent
