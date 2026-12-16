import ChannelFlags.Ranks

/-! Product coordinates need only detect nonzero input pairs. -/
open Finset
namespace ChannelFlags
set_option maxHeartbeats 1200000

open Module
variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
variable {I : Type*} {D : I → Type*} [∀ i, DivisionRing (D i)] [∀ i, Algebra K (D i)]
  {B : U →ₗ[K] V →ₗ[K] W}

structure Atlas (B : U →ₗ[K] V →ₗ[K] W) (D : I → Type*)
    [∀ i, DivisionRing (D i)] [∀ i, Algebra K (D i)] where
  u : ∀ i, U →ₗ[K] D i
  v : ∀ i, V →ₗ[K] D i
  read : ∀ i, W →ₗ[K] D i
  agrees (i : I) (x : U) (y : V) : read i (B x y) = u i x * v i y
  sees (x : U) (y : V) : x ≠ 0 → y ≠ 0 → ∃ i, u i x ≠ 0 ∧ v i y ≠ 0

variable (C : Atlas B D)
include C in
theorem Atlas.nonsingular {x : U} {y : V} (hx : x ≠ 0) (hy : y ≠ 0) : B x y ≠ 0 := by
  obtain ⟨i,hi,hj⟩ := C.sees x y hx hy
  intro h
  exact mul_ne_zero hi hj (by rw [← C.agrees,h,map_zero])

variable (X : Submodule K U) (Y : Submodule K V)
  [FiniteDimensional K X] [FiniteDimensional K Y]

include C in
theorem Atlas.right_lower (hx : 0 < finrank K X) : finrank K Y ≤ cost B X Y := by
  haveI := map₂_finite B X Y
  obtain ⟨x,h,e⟩ := (pos_iff X).mp hx
  rw [← full_on Y (B x) (fun y _ hy => Classical.byContradiction fun f => C.nonsingular e f hy)]
  apply Submodule.finrank_mono
  rintro _ ⟨y,hy,rfl⟩
  exact Submodule.apply_mem_map₂ B h hy

include C in
theorem Atlas.left_lower (hy : 0 < finrank K Y) : finrank K X ≤ cost B X Y := by
  haveI := map₂_finite B X Y
  obtain ⟨y,h,e⟩ := (pos_iff Y).mp hy
  rw [← full_on X (B.flip y) (fun x _ hx => Classical.byContradiction fun f => C.nonsingular f e hx)]
  apply Submodule.finrank_mono
  rintro _ ⟨x,hx,rfl⟩
  exact Submodule.apply_mem_map₂ B hx h

omit [FiniteDimensional K X] [FiniteDimensional K Y] in
theorem Atlas.project (i : I) :
    ((X.map (C.u i)) * (Y.map (C.v i))) ≤ (Submodule.map₂ B X Y).map (C.read i) := by
  apply Submodule.mul_le.mpr
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact ⟨B x y,Submodule.apply_mem_map₂ B hx hy,C.agrees i x y⟩
end ChannelFlags
