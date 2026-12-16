import BinaryHyperplanes

/-!
External statements, using only Mathlib notation.
The examples use the vector space (ZMod 2)^3 in product coordinates.
-/

open Module Function
namespace BinaryTests

theorem count {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W]
    (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] W) (same : finrank (ZMod 2) V = finrank (ZMod 2) W)
    (big : 4 ≤ finrank (ZMod 2) V) (s : ∀ x y, B x y = B y x)
    (nz : ∀ x y, B x y = 0 → x = 0 ∨ y = 0)
    (U : Submodule (ZMod 2) V) (cod : finrank (ZMod 2) U + 1 = finrank (ZMod 2) V)
    (e : W) (ne : e ≠ 0) :
    let m := Nat.card {p : U × U // B p.1 p.2 = e}
    finrank (ZMod 2) V ≤ 2 * m + 2 ∧
      finrank (ZMod 2) V + 1 + 2 * m ≤ 2^finrank (ZMod 2) V :=
  BinaryHyperplanes.hyperplane_bounds B same big s nz U cod e ne

theorem cover {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W]
    (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] W) (same : finrank (ZMod 2) V = finrank (ZMod 2) W)
    (big : 4 ≤ finrank (ZMod 2) V) (s : ∀ x y, B x y = B y x)
    (nz : ∀ x y, B x y = 0 → x = 0 ∨ y = 0)
    (U : Submodule (ZMod 2) V) (cod : finrank (ZMod 2) U + 1 = finrank (ZMod 2) V) (e : W) :
    ∃ x ∈ U, ∃ y ∈ U, B x y = e :=
  BinaryHyperplanes.cover B same big s nz U cod e

theorem obstruction {V W : Type*}
    [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] [FiniteDimensional (ZMod 2) W]
    (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] W) (same : finrank (ZMod 2) V = finrank (ZMod 2) W)
    (big : 4 ≤ finrank (ZMod 2) V) (s : ∀ x y, B x y = B y x)
    (nz : ∀ x y, B x y = 0 → x = 0 ∨ y = 0)
    (U : Submodule (ZMod 2) V) (cod : finrank (ZMod 2) U + 1 = finrank (ZMod 2) V)
    {T : Type*} [AddCommGroup T] [Module (ZMod 2) T]
    (p : W →ₗ[ZMod 2] T) (drop : ¬Injective p) :
    ∃ x ∈ U, ∃ y ∈ U, x ≠ 0 ∧ y ≠ 0 ∧ p (B x y) = 0 :=
  BinaryHyperplanes.obstruction B same big s nz U cod p drop

theorem sharp :
    let V := (ZMod 2) × (ZMod 2) × (ZMod 2)
    ∃ (B : V →ₗ[ZMod 2] V →ₗ[ZMod 2] V) (U : Submodule (ZMod 2) V) (e : V),
    finrank (ZMod 2) V = 3 ∧ finrank (ZMod 2) U = 2 ∧ e ≠ 0 ∧
    (∀ x y, B x y = B y x) ∧ (∀ x y, B x y = 0 → x = 0 ∨ y = 0) ∧
    ∀ x ∈ U, ∀ y ∈ U, B x y ≠ e :=
  BinaryHyperplanes.example_three

#print axioms count
#print axioms cover
#print axioms obstruction
#print axioms sharp
end BinaryTests
