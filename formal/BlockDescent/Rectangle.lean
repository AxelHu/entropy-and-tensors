import BiasCompression.Annihilator
import Mathlib.Algebra.Module.CharacterModule
import LayerCriterion.Criterion

/-! Weighted maximal rectangles for an entire pencil of bicharacters. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {X Y H C : Type*} [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup H] [AddCommGroup C] {p q : ℕ}


abbrev Pencil (H X Y C : Type*) [AddCommGroup X] [AddCommGroup Y]
    [AddCommGroup H] [AddCommGroup C] := H →ₗ[ℤ] X →ₗ[ℤ] Y →ₗ[ℤ] C

def swap (φ : Pencil H X Y C) : Pencil H Y X C where
  toFun h := (φ h).flip
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

def ZeroOn (φ : Pencil H X Y C) (S : Submodule ℤ X) (T : Submodule ℤ Y) :=
  ∀ h x, x ∈ S → ∀ y, y ∈ T → φ h x y = 0

structure Best (φ : Pencil H X Y C) (p q : ℕ)
    (S : Submodule ℤ X) (T : Submodule ℤ Y) : Prop where
  zero : ZeroOn φ S T
  max : ∀ L R, ZeroOn φ L R →
      Nat.card L ^ p * Nat.card R ^ q ≤ Nat.card S ^ p * Nat.card T ^ q

lemma Best.swap {φ : Pencil H X Y C} {S : Submodule ℤ X} {T : Submodule ℤ Y}
    (h : Best φ p q S T) : Best (BlockDescent.swap φ) q p T S := by
  refine ⟨fun a y hy x hx => h.zero a x hx y hy,fun L R z => ?_⟩
  rw [mul_comm,mul_comm (Nat.card T ^ q)]
  exact h.max R L (fun a x hx y hy => z a y hy x hx)

theorem best [Finite X] [Finite Y] (φ : Pencil H X Y C) (p q : ℕ) :
    ∃ S T, Best φ p q S T := by
  classical
  let B := {st : Submodule ℤ X × Submodule ℤ Y // ZeroOn φ st.1 st.2}
  letI : Nonempty B := ⟨⟨(⊥,⊥),by
    intro h x hx y hy
    change x ∈ (⊥ : Submodule ℤ X) at hx
    rw [show x = 0 by simpa using hx]; simp⟩⟩
  letI := Fintype.ofFinite B
  obtain ⟨st,_,hm⟩ := Finset.exists_max_image (univ : Finset B)
    (fun z => Nat.card z.val.1 ^ p * Nat.card z.val.2 ^ q) univ_nonempty
  exact ⟨_,_,st.property,fun L R h => hm ⟨(L,R),h⟩ (mem_univ _)⟩

end
end BlockDescent
