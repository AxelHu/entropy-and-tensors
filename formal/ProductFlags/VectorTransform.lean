import ProductFlags.Transfer
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Subalgebra

/-! Linear Kemperman transforms in a division algebra. -/
open Finset
namespace ProductFlags
set_option maxHeartbeats 1200000

open Module
variable {K D : Type*} [Field K] [DivisionRing D] [Algebra K D]

theorem image_rank (f : D →ₗ[K] D) (hf : Function.Injective f) (U : Submodule K D) :
    finrank K (U.map f) = finrank K U :=
  (Submodule.equivMapOfInjective f hf U).finrank_eq.symm

private theorem balance (U : Submodule K D) [FiniteDimensional K U] (f : D →ₗ[K] D)
    (hf : Function.Injective f) :
    finrank K ↥(U ⊔ U.map f) + finrank K ↥(U ⊓ U.comap f) =
      finrank K U + finrank K U := by
  have i : (U ⊓ U.comap f).map f = U ⊓ U.map f := by
    rw [Submodule.map_inf f hf, Submodule.map_comap_eq]
    apply le_antisymm
    · exact le_inf (le_trans inf_le_right inf_le_right) inf_le_left
    · exact le_inf inf_le_right (le_inf (le_trans inf_le_right (by
        rintro _ ⟨x, _, rfl⟩
        exact ⟨x, rfl⟩)) inf_le_left)
  rw [← image_rank f hf (U ⊓ U.comap f), i, Submodule.finrank_sup_add_finrank_inf_eq,
    image_rank f hf]

theorem avoid_vectors (U V H : Submodule K D) [FiniteDimensional K H]
    (hne : (1 : D) ∉ H) (hu : U ≤ H) (hv : V ≤ H) (hp : U * V ≤ H) :
    finrank K U + finrank K V ≤ finrank K H := by
  let P := fun a b : ℕ => ∃ X Y : Submodule K D, X ≤ H ∧ Y ≤ H ∧ X * Y ≤ H ∧
      finrank K X = a ∧ finrank K Y = b
  refine transfer (P := P) (fun {a b} ⟨X,Y,hx,hy,_,ha,hb⟩ => ?_) ?_
    ⟨U,V,hu,hv,hp,rfl,rfl⟩
  · exact ⟨ha ▸ Submodule.finrank_mono hx, hb ▸ Submodule.finrank_mono hy⟩
  rintro a b ⟨X,Y,hx,hy,hxy,rfl,rfl⟩ bad
  haveI := Submodule.finiteDimensional_of_le hx
  haveI := Submodule.finiteDimensional_of_le hy
  obtain ⟨z,hz,hz'⟩ : ∃ z ∈ X ⊓ Y, z ≠ 0 := by
    by_contra! h
    have h₀ : X ⊓ Y = ⊥ := le_bot_iff.mp fun x h' => by simpa only [Submodule.mem_bot] using h x h'
    have e := Submodule.finrank_sup_add_finrank_inf_eq X Y
    rw [Submodule.finrank_eq_zero.mpr h₀] at e
    have := Submodule.finrank_mono (sup_le hx hy)
    omega
  let R := LinearMap.mulRight K z
  let L := LinearMap.mulLeft K z
  have hr : Function.Injective R := fun _ _ => mul_right_cancel₀ hz'
  have hl : Function.Injective L := fun _ _ => mul_left_cancel₀ hz'
  have prod := Submodule.mul_le.mp hxy
  have hxr : X ⊔ X.map R ≤ H := sup_le hx (by
    rintro _ ⟨x,ex,rfl⟩; exact prod x ex z hz.2)
  have hyl : Y ⊔ Y.map L ≤ H := sup_le hy (by
    rintro _ ⟨y,ey,rfl⟩; exact prod z hz.1 y ey)
  have hstrict : X < X ⊔ X.map R := by
    refine lt_of_le_of_ne le_sup_left fun e => ?_
    have em := Submodule.eq_of_le_of_finrank_eq
      (show X.map R ≤ X from le_trans le_sup_right e.ge) (image_rank R hr X)
    have hm : z ∈ X.map R := by rw [em]; exact hz.1
    obtain ⟨x,ex,hxz⟩ := hm
    have : x = 1 := hr (hxz.trans (one_mul z).symm)
    exact hne (hx (this ▸ ex))
  haveI := Submodule.finiteDimensional_of_le hxr
  refine ⟨_,_,_,_, ⟨X ⊔ X.map R, Y ⊓ Y.comap L, hxr, inf_le_left.trans hy,
    Submodule.mul_le.mpr ?_,rfl,rfl⟩,
    ⟨X ⊓ X.comap R, Y ⊔ Y.map L, inf_le_left.trans hx, hyl,
    Submodule.mul_le.mpr ?_,rfl,rfl⟩,
    balance X R hr, (Nat.add_comm _ _).trans (balance Y L hl),
    Submodule.finrank_lt_finrank_of_lt hstrict⟩
  · intro x ex y ey
    obtain ⟨a,ea,_,⟨b,eb,rfl⟩,rfl⟩ := Submodule.mem_sup.mp ex
    rw [add_mul]
    exact H.add_mem (prod _ ea _ ey.1) (by
      change b * z * y ∈ H
      rw [mul_assoc]; exact prod b eb _ ey.2)
  · intro x ex y ey
    obtain ⟨a,ea,_,⟨b,eb,rfl⟩,rfl⟩ := Submodule.mem_sup.mp ey
    rw [mul_add]
    exact H.add_mem (prod _ ex.1 _ ea) (by
      change x * (z * b) ∈ H
      rw [← mul_assoc]; exact prod _ ex.2 _ eb)

end ProductFlags
