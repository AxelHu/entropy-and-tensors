import ChannelFlags.Charts

/-! Rank accounting for one coordinate and the invisible part. -/
open Finset
namespace ChannelFlags
set_option maxHeartbeats 1200000

open Module
variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
variable {I : Type*} {D : I → Type*} [∀ i, DivisionRing (D i)] [∀ i, Algebra K (D i)]
  {B : U →ₗ[K] V →ₗ[K] W}
variable (C : Atlas B D) (X : Submodule K U) (Y : Submodule K V)
  [FiniteDimensional K X] [FiniteDimensional K Y]

theorem Atlas.bill (i : I) (P : Submodule K W)
    (le : P ≤ Submodule.map₂ B X Y) (zero : P ≤ LinearMap.ker (C.read i)) :
    finrank K ↥(X.map (C.u i) * Y.map (C.v i)) + finrank K P ≤ cost B X Y := by
  haveI := map₂_finite B X Y
  haveI := Submodule.finiteDimensional_of_le
    (show Submodule.map₂ B X Y ⊓ LinearMap.ker (C.read i) ≤ Submodule.map₂ B X Y from inf_le_left)
  exact le_trans (Nat.add_le_add (Submodule.finrank_mono (C.project X Y i))
      (Submodule.finrank_mono (le_inf le zero))) (split_rank _ _).le

theorem Atlas.right_bill (i : I) :
    finrank K ↥(X.map (C.u i) * Y.map (C.v i)) +
    cost B X (Y ⊓ LinearMap.ker (C.v i)) ≤ cost B X Y := by
  apply C.bill X Y i _ (Submodule.map₂_le_map₂ le_rfl inf_le_left)
  apply Submodule.map₂_le.mpr
  intro x _ y hy
  have hv : C.v i y = 0 := hy.2
  rw [LinearMap.mem_ker,C.agrees,hv,mul_zero]

theorem Atlas.left_bill (i : I) (y : V) (hy : y ∈ Y) (ne : C.v i y ≠ 0) :
    finrank K (X.map (C.u i)) +
    cost B (X ⊓ LinearMap.ker (C.u i)) Y ≤ cost B X Y := by
  have pay := C.bill X Y i (Submodule.map₂ B (X ⊓ LinearMap.ker (C.u i)) Y)
    (Submodule.map₂_le_map₂ inf_le_left le_rfl) (Submodule.map₂_le.mpr (by
      intro x hx z _
      have hu : C.u i x = 0 := hx.2
      rw [LinearMap.mem_ker,C.agrees,hu,zero_mul]))
  let R := LinearMap.mulRight K (C.v i y)
  haveI := ProductFlags.product_finite (X.map (C.u i)) (Y.map (C.v i))
  apply le_trans _ pay
  apply Nat.add_le_add_right
  rw [← ProductFlags.image_rank R (fun _ _ => mul_right_cancel₀ ne) (X.map (C.u i))]
  apply Submodule.finrank_mono
  rintro _ ⟨z,hz,rfl⟩
  exact Submodule.mul_mem_mul hz ⟨y,hy,rfl⟩

theorem Atlas.right_view (i : I) (x : U) (hx : x ∈ X) (ne : C.u i x ≠ 0) :
    finrank K (Y.map (C.v i)) ≤ finrank K ↥(X.map (C.u i) * Y.map (C.v i)) := by
  let L := LinearMap.mulLeft K (C.u i x)
  haveI := ProductFlags.product_finite (X.map (C.u i)) (Y.map (C.v i))
  rw [← ProductFlags.image_rank L (fun _ _ => mul_left_cancel₀ ne) (Y.map (C.v i))]
  apply Submodule.finrank_mono
  rintro _ ⟨z,hz,rfl⟩
  exact Submodule.mul_mem_mul ⟨x,hx,rfl⟩ hz
end ChannelFlags
