import ProductFlags.VectorJump
import Mathlib.RingTheory.Finiteness.Bilinear

/-! Core rank identities for restricting one variable to a kernel. -/
open Finset
namespace ChannelFlags
set_option maxHeartbeats 1200000

open Module
variable {K U V W : Type*} [Field K]
  [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

theorem split_rank (A : Submodule K U) [FiniteDimensional K A] (f : U →ₗ[K] V) :
    finrank K (A.map f) + finrank K ↥(A ⊓ LinearMap.ker f) = finrank K A := by
  have e := LinearMap.finrank_range_add_finrank_ker (f.domRestrict A)
  rw [LinearMap.range_domRestrict,LinearMap.ker_domRestrict] at e
  rw [← Submodule.map_comap_subtype]
  rw [← (Submodule.equivMapOfInjective A.subtype A.subtype_injective _).finrank_eq]
  exact e

theorem pos_iff (A : Submodule K U) [FiniteDimensional K A] :
    0 < finrank K A ↔ ∃ x ∈ A, x ≠ 0 := by
  rw [Nat.lt_iff_add_one_le,zero_add,Submodule.one_le_finrank_iff]
  constructor
  · intro h
    by_contra! hn
    exact h (le_bot_iff.mp (fun x hx => (Submodule.mem_bot K).mpr (hn x hx)))
  · rintro ⟨x,h,e⟩ rfl
    exact e ((Submodule.mem_bot K).mp h)

theorem map₂_finite (B : U →ₗ[K] V →ₗ[K] W) (X : Submodule K U) (Y : Submodule K V)
    [FiniteDimensional K X] [FiniteDimensional K Y] :
    FiniteDimensional K ↥(Submodule.map₂ B X Y) :=
  Module.Finite.of_fg <| Submodule.FG.map₂ B (Module.Finite.iff_fg.mp ‹FiniteDimensional K X›)
    (Module.Finite.iff_fg.mp ‹FiniteDimensional K Y›)

noncomputable def cost (B : U →ₗ[K] V →ₗ[K] W) (X : Submodule K U) (Y : Submodule K V) :=
  finrank K ↥(Submodule.map₂ B X Y)

theorem cost_mono (B : U →ₗ[K] V →ₗ[K] W)
    {X A : Submodule K U} {Y C : Submodule K V}
    [FiniteDimensional K A] [FiniteDimensional K C] (hx : X ≤ A) (hy : Y ≤ C) :
    cost B X Y ≤ cost B A C := by
  haveI := map₂_finite B A C
  exact Submodule.finrank_mono (Submodule.map₂_le_map₂ hx hy)

theorem one_map (X : Submodule K U) [FiniteDimensional K X] (f : U →ₗ[K] V)
    (x : U) (hx : x ∈ X) (ne : f x ≠ 0) : 0 < finrank K (X.map f) :=
  (pos_iff _).mpr ⟨f x,⟨x,hx,rfl⟩,ne⟩

theorem full_on (X : Submodule K U) [FiniteDimensional K X] (f : U →ₗ[K] V)
    (inj : ∀ x ∈ X, f x = 0 → x = 0) : finrank K (X.map f) = finrank K X := by
  have e := split_rank X f
  have h : X ⊓ LinearMap.ker f = ⊥ :=
    le_bot_iff.mp fun x hx => (Submodule.mem_bot K).mpr (inj x hx.1 hx.2)
  have h0 := Submodule.finrank_eq_zero.mpr h
  omega
end ChannelFlags
