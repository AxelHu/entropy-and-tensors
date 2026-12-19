import BinaryHyperplanes

open Module Function
open BinaryHyperplanes.Reconstruction
open BinaryHyperplanes (K)

namespace BinaryHyperplaneReconstructionTests

variable {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem test_permutation (B : V →ₗ[K] V →ₗ[K] V)
    (s : ∀ x y,B x y=B y x) (nz : ∀ x y,B x y=0 → x=0 ∨ y=0)
    (n : ∀ x,B x x=x) (d : 4≤finrank K V) :
    ∃ h : Dual K V → V, Bijective h ∧ ∀ c e : Dual K V, e≠0 →
      ((∀ x, e x=0 → (∀ y, e y=0 → c (B x y)=0) → x=0) ↔ e (h c)=1) :=
  ⟨pivot B nz,pivot_bijective B nz n, fun c e he => test_is_component B s nz n (by omega) c e he⟩

theorem reconstruction (B B' : V →ₗ[K] V →ₗ[K] V)
    (s : ∀ x y,B x y=B y x) (s' : ∀ x y,B' x y=B' y x)
    (nz : ∀ x y,B x y=0 → x=0 ∨ y=0) (nz' : ∀ x y,B' x y=0 → x=0 ∨ y=0)
    (n : ∀ x,B x x=x) (n' : ∀ x,B' x x=x) (d : 4≤finrank K V)
    (h : ∀ c e : Dual K V, e≠0 →
      ((∀ x, e x=0 → (∀ y, e y=0 → c (B x y)=0) → x=0) ↔
       (∀ x, e x=0 → (∀ y, e y=0 → c (B' x y)=0) → x=0))) : B=B' :=
  reconstruct B B' s s' nz nz' n n' d h

end BinaryHyperplaneReconstructionTests
