import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A basis of actual finite words and inverse-closure inside the generated algebra. -/
noncomputable section
namespace AffineOverlap
open Finset
open scoped Classical
variable {R : Type*} [Ring R] [Algebra ℝ R] [FiniteDimensional ℝ R]

abbrev hull (H : Submonoid R) := Algebra.adjoin ℝ (H : Set R)

def actual (H : Submonoid R) : Set (hull H) := {x | (x : R) ∈ H}

omit [FiniteDimensional ℝ R] in
lemma actual_span (H : Submonoid R) : Submodule.span ℝ (actual H) = ⊤ := by
  let p : Submodule ℝ R := (hull H).toSubmodule
  have h : p.subtype '' actual H = (H : Set R) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, Algebra.subset_adjoin hx⟩, hx, rfl⟩
  apply Submodule.map_injective_of_injective p.subtype_injective
  rw [Submodule.map_span, h, Submodule.map_subtype_top]
  change _ = (Algebra.adjoin ℝ (H : Set R)).toSubmodule
  rw [Algebra.adjoin_eq_span, Submonoid.closure_eq]

theorem actual_basis (H : Submonoid R) :
    ∃ B : Set (hull H), B ⊆ actual H ∧ Finite B ∧
      ∃ b : Module.Basis B ℝ (hull H), ∀ i, b i = i.1 := by
  obtain ⟨B,hB,hs,hi⟩ := exists_linearIndependent ℝ (actual H)
  have h : ⊤ ≤ Submodule.span ℝ (Set.range (Subtype.val : B → hull H)) := by
    rw [Subtype.range_coe, hs, actual_span]
  exact ⟨B,hB,hi.finite,Module.Basis.mk hi h,Module.Basis.mk_apply hi h⟩

/-- In finite dimension a left inverse of an element of the algebra
belongs to that algebra. The inverse need not be a positive word. -/
theorem left_inverse_mem (S : Subalgebra ℝ R) {x y : R} (hx : x ∈ S)
    (hy : y * x = 1) : y ∈ S := by
  let X : S := ⟨x,hx⟩
  have hi : Function.Injective (LinearMap.mulLeft ℝ X) := by
    intro a b h
    have e : x * (a : R) = x * (b : R) := congrArg Subtype.val h
    have t := congrArg (fun z => y*z) e
    simp only [← mul_assoc,hy,one_mul] at t
    exact Subtype.ext t
  obtain ⟨z,hz⟩ := LinearMap.injective_iff_surjective.mp hi 1
  have g : x * (z : R) = 1 := congrArg Subtype.val hz
  have e : (z : R) = y := by
    calc
      _ = y * x * (z : R) := by rw [hy,one_mul]
      _ = y := by rw [mul_assoc,g,mul_one]
  exact e ▸ z.property

end AffineOverlap
