import SliceDescent.CubicBox
import SliceDescent.Failure

/-! The same examples separate homogeneous strength from geometric
strength for cubics, with exact ground-field value. -/
namespace SliceDescent.Prime
open Finset
noncomputable section
variable {p r d : ℕ}

open ZeroSums Cubic
variable {K : Type*} [Field K] [Fact p.Prime]

theorem cubic_failure [CharP K p] (h : ¬FiniteDimensional (Pows K p) K) (r : ℕ) :
    ∃ T : (Fin 3 → Digits p r) → K, strength (form T) = p^r ∧
      (strength (extend (AlgebraicClosure K) T) : ℝ) ≤ 3 * kappa p 3 ^ r := by
  obtain ⟨T,hT,hb⟩ := (failure h (by decide : 2 < 3)).2 r
  refine ⟨T,(equals T).trans hT,?_⟩
  rw [extend_equals]
  exact_mod_cast hb

theorem rational_cubic (p : ℕ) [Fact p.Prime] (R : ℕ) :
    ∃ (r : ℕ) (T : (Fin 3 → Digits p r) → Ground p),
      R * strength (extend (AlgebraicClosure (Ground p)) T) < strength (form T) := by
  obtain ⟨r,T,h⟩ := rational_unbounded p (by decide : 2 < 3) R
  exact ⟨r,T,by rw [extend_equals,equals]; exact h⟩

end
end SliceDescent.Prime

#print axioms SliceDescent.Cubic.equals
#print axioms SliceDescent.Prime.cubic_failure
#print axioms SliceDescent.Prime.rational_cubic
