import SliceDescent.Infinite
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! A relation among radical monomials descends by Frobenius. -/
namespace SliceDescent.Prime
open Finset ZeroSums
noncomputable section
variable {p r : ℕ} [Fact p.Prime]
variable {F K : Type*} [Field F] [Field K] [Algebra F K] [CharP K p]
variable {L : Type*} [Field L] [Algebra K L] [CharP L p]
  {t : Fin r → K} {s : Fin r → L}

theorem lift_free (h : ∀ i, algebraMap K L (t i) = s i ^ p)
    (ht : Free (Pows K p) (weight (p:=p) t)) : Free K (weight (p:=p) s) := by
  intro x hx
  have he : ∑ a, weight t a * algebraMap (Pows K p) K (digits (x a)) = 0 := by
    apply (algebraMap K L).injective
    rw [map_zero,map_sum]
    have z := congrArg (frobenius L p) hx
    rw [map_sum,map_zero] at z
    rw [← z]
    apply sum_congr rfl
    intro a _
    have xd : algebraMap (Pows K p) K (digits (x a)) = x a ^ p := rfl
    rw [map_mul,xd,map_pow,frobenius_def,mul_pow]
    simp only [weight,map_prod,map_pow,h,← pow_mul,← prod_pow,Nat.mul_comm]
  have hz := ht (fun a => digits (x a)) he
  funext a
  exact eq_zero_of_pow_eq_zero (show x a ^ p = 0 from
    congrArg (algebraMap (Pows K p) K) (congrFun hz a))

theorem free_roots (h : ¬FiniteDimensional (Pows K p) K)
    (L : Type*) [Field L] [Algebra K L] [CharP L p] [IsAlgClosed L] (r : ℕ) :
    ∃ (t : Fin r → K) (s : Fin r → L), (∀ i, algebraMap K L (t i) = s i^p) ∧
        Free K (weight (p:=p) s) := by
  obtain ⟨t,ht⟩ := p_independent h r
  choose s hs using fun i => IsAlgClosed.exists_pow_nat_eq (algebraMap K L (t i))
    (Fact.out : p.Prime).pos
  exact ⟨t,s,fun i => (hs i).symm,lift_free (fun i => (hs i).symm) ht⟩

end
end SliceDescent.Prime
