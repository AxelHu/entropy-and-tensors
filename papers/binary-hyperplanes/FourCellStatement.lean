import BinaryHyperplanes
open Module
open BinaryHyperplanes (K)
namespace BinaryHyperplaneFourCellTests

theorem explicit_counts {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (B : V→ₗ[K] V→ₗ[K] W) (dim : finrank K V=finrank K W)
    (sym : ∀ x y,B x y=B y x) (nz : ∀ x y,B x y=0 → x=0 ∨ y=0)
    (ell : Dual K V) (h : ell≠0) (e : W) (he : e≠0) :
    let t := 2^finrank K ell.ker
    let m := Nat.card {p : ell.ker×ell.ker // B p.1.val p.2.val=e}
    Nat.card {p : V×V // B p.1 p.2=e ∧ ell p.1=0 ∧ ell p.2=1}=t-1-m ∧
    Nat.card {p : V×V // B p.1 p.2=e ∧ ell p.1=1 ∧ ell p.2=0}=t-1-m ∧
    Nat.card {p : V×V // B p.1 p.2=e ∧ ell p.1=1 ∧ ell p.2=1}=m+1 := by
  have u := BinaryHyperplanes.FourCells.four_cell_counts B dim sym nz ell h e he
  dsimp only at u ⊢
  rwa [BinaryHyperplanes.FourCells.zero_cell_eq_representations] at u

/-- Every prescribed pair of input bits occurs for each nonzero output
once the common dimension is at least four. -/
theorem prescribed_bits {V W : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (B : V →ₗ[K] V →ₗ[K] W) (dim : finrank K V = finrank K W) (big : 4 ≤ finrank K V)
    (sym : ∀ x y, B x y = B y x) (nz : ∀ x y, B x y = 0 → x = 0 ∨ y = 0)
    (ell : Dual K V) (h : ell ≠ 0) (e : W) (he : e ≠ 0) (i j : K) :
    ∃ x y, B x y = e ∧ ell x = i ∧ ell y = j :=
  BinaryHyperplanes.FourCells.all_prescribed_bits B dim big sym nz ell h e he i j

end BinaryHyperplaneFourCellTests
