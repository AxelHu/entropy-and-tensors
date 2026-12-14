import SliceDescent.Squarefree
import SliceDescent.CubeRank
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer

/-! A single fixed rational function field for all the counterexamples. -/
namespace SliceDescent
open Finset MvPolynomial
noncomputable section
variable {n : ℕ}

abbrev Ground := FractionRing Poly
def param (i : Fin n) : Ground := algebraMap Poly Ground (X i.val)

theorem independent_rat {x : Chart (Fin n) Ground}
    (h : ∑ A, rad param A * x A ^ 2 = 0) : x = 0 := by
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors Poly) x
  have ex (A : Finset (Fin n)) : ∃ g : Poly,
      algebraMap Poly Ground g = algebraMap Poly Ground b.val * x A := by
    rw [← Algebra.smul_def]
    exact hb A
  choose f hf using ex
  have he : ∑ A : Finset (Fin n), (∏ i ∈ A, X i.val) * f A^2 = 0 := by
    apply IsFractionRing.injective Poly Ground
    rw [map_zero,← mul_zero ((algebraMap Poly Ground b.val)^2)]
    conv_rhs => rw [← h,mul_sum]
    rw [map_sum]
    apply sum_congr rfl
    intro A _
    rw [map_mul,map_prod,map_pow,hf,mul_pow]
    exact mul_left_comm _ _ _
  have eq := independent_poly he
  have hn : algebraMap Poly Ground b.val ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Poly Ground)).mpr
      (nonZeroDivisors.ne_zero b.property)
  funext A
  have hA := hf A
  rw [eq,Pi.zero_apply,map_zero] at hA
  exact (mul_eq_zero.mp hA.symm).resolve_left hn

theorem roots_free {L : Type*} [Field L] [Algebra Ground L] [CharP L 2]
    {s : Fin n → L} (hs : ∀ i, algebraMap Ground L (param i) = (s i)^2) :
    FreeRoots Ground s := by
  intro x hx
  apply independent_rat
  apply (algebraMap Ground L).injective
  rw [map_zero,map_sum]
  have e := congrArg (frobenius L 2) hx
  rw [pack,map_sum,map_zero] at e
  rw [← e]
  apply sum_congr rfl
  intro A _
  rw [map_mul,squared hs,map_pow,frobenius_def,mul_pow]

end
end SliceDescent
