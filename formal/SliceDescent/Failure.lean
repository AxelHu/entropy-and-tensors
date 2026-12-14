import SliceDescent.Kappa
import SliceDescent.PrimeDrop
import SliceDescent.RationalPrime

/-! The fixed-field counterexample (Theorem 1.1), in every positive
characteristic and every order d ≥ 3. The overfield in both statements
is the actual algebraic closure. -/
namespace SliceDescent.Prime
open Finset
noncomputable section
variable {p r d : ℕ}

variable {K : Type*} [Field K] [Fact p.Prime]

theorem failure [CharP K p] (h : ¬FiniteDimensional (Pows K p) K) (hd : 2 < d) :
    kappa p d < p ∧
    ∀ r, ∃ T : (Fin d → Digits p r) → K, sr K (form T) = p^r ∧
      (sr (AlgebraicClosure K) (extend (AlgebraicClosure K) T) : ℝ) ≤ d * kappa p d ^ r := by
  obtain ⟨x,hx,h1,eq,hp⟩ := optimum (Fact.out : p.Prime).one_lt hd
  refine ⟨hp,?_⟩
  intro r
  obtain ⟨T,hT,he⟩ := exponential (AlgebraicClosure K) h hd.le r
  exact ⟨T,hT,eq.symm ▸ he x hx h1⟩

theorem rational_unbounded (p : ℕ) [Fact p.Prime] (hd : 2 < d) (R : ℕ) :
    ∃ (r : ℕ) (T : (Fin d → Digits p r) → Ground p),
      R * sr (AlgebraicClosure (Ground p)) (extend (AlgebraicClosure (Ground p)) T) <
      sr (Ground p) (form T) := by
  letI : CharP (Ground p) p :=
    charP_of_injective_algebraMap (IsFractionRing.injective (Poly p) (Ground p)) p
  exact unbounded _ infinite_rat hd R

end
end SliceDescent.Prime

#print axioms SliceDescent.Prime.failure
#print axioms SliceDescent.Prime.rational_unbounded
