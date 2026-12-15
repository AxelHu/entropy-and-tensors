import MarkedComplexity.Design
import MarkedComplexity.Uniformity

namespace MarkedComplexity
open Finset Filter
open scoped Topology

def Bounded {n : ℕ} (f : Word n → ℂ) : Prop := ∀ x, ‖f x‖ ≤ 1

/-- The proposed estimate, specialized to these rows and the marked index. -/
def Proposed : Prop := ∃ M : ℕ, ∀ n : ℕ, 1 ≤ n →
  ∀ f : Word n → ℂ, ∀ g : J → Word n → ℂ, Bounded f → (∀ j, Bounded (g j)) →
    ‖Λ f g‖ ≤ U₂ f ^ ((2 : ℝ) ^ M)⁻¹

theorem no_power : ¬ Proposed := by
  rintro ⟨M,h⟩
  exact (violate (n := 1) le_rfl ((2 : ℝ) ^ M)⁻¹ (by positivity)).not_ge
    (h 1 le_rfl main tests (fun x ↦ (unit_main x).le) (fun j x ↦ (unit_tests j x).le))

theorem counterexample :
    (∀ i, rows i ≠ 0) ∧
    (∀ i j a, rows i = (a : F) • rows j → i = j) ∧
    (Dep 1 ∧ ∀ t > 1, ¬Dep t) ∧ ¬ Proposed ∧
    (∀ δ : ℝ, 0 < δ → ∀ N : ℕ, ∃ n ≥ N, 1 ≤ n ∧
      ∃ f : Word n → ℂ, ∃ g : J → Word n → ℂ, Bounded f ∧ (∀ j, Bounded (g j)) ∧
      U₂ f < δ ∧ Λ f g = 1) := by
  refine ⟨rows_nonzero, nonproportional, threshold, no_power, fun δ hδ N ↦ ?_⟩
  obtain ⟨n,hn,h1,h2⟩ := ((eventually_ge_atTop N).and
    ((eventually_ge_atTop 1).and (decay.eventually (gt_mem_nhds hδ)))).exists
  exact ⟨n,hn,h1,main,tests,fun x ↦ (unit_main x).le,fun j x ↦ (unit_tests j x).le,h2,average _⟩

end MarkedComplexity
