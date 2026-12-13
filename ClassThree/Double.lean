import ClassThree.Cut

/-! # Two errors with symmetric difference -/
namespace ClassThree
open Subgroup
variable {L W : Type*} [CommGroup L] [CommGroup W] [Finite L] [Finite W]

theorem doubleCut (f g : L → L →* W) (hs : ∀ x y, (f x / g x) y = (f y / g y) x)
    (hc : Cyclic f) (A B : Subgroup (L →* W)) (hf : ∀ x, f x ∈ A) (hg : ∀ x, g x ∈ B) :
    ∃ (J : Subgroup L) (V : Subgroup (L →* W)), (∀ x ∈ J, f x = g x) ∧
      (∀ x ∈ J, f x ∈ V) ∧ (∀ a ∈ V, ∀ x ∈ J, a x = 1) ∧
      Nat.card L * Nat.card V ≤ Nat.card J * (Nat.card A * Nat.card B) := by
  let δ := MonoidHom.mk' (fun x => f x / g x) (by
    intro x y
    apply MonoidHom.ext
    intro z
    rw [MonoidHom.mul_apply,hs (x*y),hs x,hs y,map_mul])
  let U := A ⊓ B
  let D := δ.range ⊓ U
  have he (x : L) (h : x ∈ δ.ker) : f x = g x :=
    div_eq_one.mp (MonoidHom.mem_ker.mp h)
  have hz : ∀ u ∈ D, ∀ x ∈ δ.ker, u x = 1 := by
    rintro u ⟨⟨y,rfl⟩,_⟩ x hx
    exact (hs y x).trans (DFunLike.congr_fun (MonoidHom.mem_ker.mp hx) y)
  have hu (x : L) (h : x ∈ δ.ker) : f x ∈ U :=
    ⟨hf x,(he x h).symm ▸ hg x⟩
  obtain ⟨J,V,hj,hd,hv,hz',hsize⟩ := cut f hc δ.ker D U inf_le_right hz hu
  refine ⟨J,V,fun x h => he x (hj h),hv,hz',?_⟩
  have hsub : δ.range ⊔ U ≤ A ⊔ B := by
    refine sup_le ?_ (inf_le_left.trans le_sup_left)
    rintro _ ⟨x,rfl⟩
    exact (A ⊔ B : Subgroup (L →* W)).div_mem
      ((show A ≤ A ⊔ B from le_sup_left) (hf x))
      ((show B ≤ A ⊔ B from le_sup_right) (hg x))
  have hi : Nat.card δ.range * Nat.card U ≤ Nat.card (A ⊔ B : Subgroup (L →* W)) * Nat.card V := by
    rw [← inter_card]
    exact Nat.mul_le_mul (mono hsub) (mono hd)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < Nat.card V from Nat.card_pos)
  rw [split δ,← inter_card A B]
  calc
    _ = Nat.card δ.range * (Nat.card δ.ker * Nat.card V ^ 2) := by ring
    _ ≤ Nat.card δ.range * (Nat.card J * Nat.card U ^ 2) := Nat.mul_le_mul_left _ hsize
    _ = (Nat.card J * Nat.card U) * (Nat.card δ.range * Nat.card U) := by ring
    _ ≤ (Nat.card J * Nat.card U) * (Nat.card (A ⊔ B : Subgroup (L →* W)) * Nat.card V) :=
      Nat.mul_le_mul_left _ hi
    _ = _ := by unfold U; ring

end ClassThree
