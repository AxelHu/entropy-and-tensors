import AffineOverlap.GuardBasis

/-! Probe a fixed input vector uniformly in all preceding matrices. -/
noncomputable section
namespace AffineOverlap
open Finset
open scoped Classical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

abbrev Op (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E →L[ℝ] E


def probe (M : Op E) (x : E) : Op E →ₗ[ℝ] E where
  toFun g := M (g x)
  map_add' u v := by simp
  map_smul' c u := by simp

def guardEnergy {ι : Type*} [Fintype ι] (g : ι → Op E) (M : Op E) (x : E) :=
  ∑ i, ‖M (g i x)‖^2

/-- The orbit norm controls a right step even though the embedding
M may be arbitrarily ill-conditioned. Every member of the probing
family belongs to the given monoid, not merely to the generated algebra. -/
theorem matrix_guard (H : Submonoid (Op E)) :
    ∃ B : Set (hull H), ∃ _ : Fintype B, ∃ g : B → Op E, ∃ C : ℝ,
      0 ≤ C ∧ (∀ i, g i ∈ H) ∧
      (∀ (M : Op E) (x : E), guardEnergy g M x = 0 → M x = 0) ∧
      ∀ (M P Q : Op E) (x : E), P ∈ H → Q * P = 1 → P * Q = 1 →
        guardEnergy g (M*P) x ≤ C * ‖P‖^2 * guardEnergy g M x ∧
        guardEnergy g M x ≤ C * ‖Q‖^2 * guardEnergy g (M*P) x := by
  obtain ⟨B,inst,g,C,hC,hg,hz,h⟩ := guard_basis (E := E) H
  exact ⟨B,inst,g,C,hC,hg,fun M x => hz (probe M x),fun M P Q x => h (probe M x) P Q⟩

end AffineOverlap
