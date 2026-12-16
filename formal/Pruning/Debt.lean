import Pruning.Peel

/-! The charge of any other observation rises by at most the payment on the current one. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

open scoped Classical
variable {I X : Type} [Fintype I] [Fintype X]

noncomputable section

def debt (k : ℕ) (D : List (X → I)) (L : Mix (X → ℝ)) (x : X) :=
  L.avg (fun ν => ν x * due k D ν x)

def probe (L : Mix (X → ℝ)) (x : X) (s : Finset X) :=
  L.avg (fun ν => ν x * mass ν s)

theorem debts {B : ℝ} {K : ℕ} (D : List (X → I))
    {μ : X → ℝ} (hp : ∀ x, 0 ≤ μ x) {L : Mix (X → ℝ)}
    (h : Pulse B (fun x => due (2*K) D μ x / K) μ L)
    (cutoff : L.all (fun ν => ∀ x, due (2*K) D ν x ≤ due (2*K) D μ x / K))
    (x : X) :
    debt (2*K) D L x ≤ μ x * due (2*K) D μ x / K ∧
    (∀ E : List (X → I), debt (2*K) E L x ≤
      μ x * due (2*K) E μ x + μ x * due (2*K) D μ x / K) ∧
    (∀ s, probe L x s ≤ μ x * mass μ s + μ x * due (2*K) D μ x / K) := by
  have hpair (s) : probe L x s ≤ μ x * mass μ s + μ x * due (2*K) D μ x / K := by
    simpa only [probe,mul_add,mul_div_assoc] using h.pair x s
  refine ⟨?_,?_,hpair⟩
  · rw [mul_div_assoc,← h.mean x,← Mix.right]
    exact Mix.lower (Mix.join h.good cutoff) fun ν e =>
      mul_le_mul_of_nonneg_left (e.2 x) (e.1 x).1
  · intro E
    refine le_trans ?_ (hpair (bill (2*K) E μ x))
    exact Mix.lower h.good fun ν z =>
      mul_le_mul_of_nonneg_left (due_le hp z _ _ x) (z x).1

theorem ledger {K : ℕ} (D : List (X → I))
    (L : Mix (X → ℝ)) (f : (X → ℝ) → Mix (X → ℝ)) (x : X)
    (h : L.all (fun ν =>
      debt (2*K) D (f ν) x ≤ ν x * due (2*K) D ν x / K ∧
      (∀ E : List (X → I), debt (2*K) E (f ν) x ≤
        ν x * due (2*K) E ν x + ν x * due (2*K) D ν x / K) ∧
      (∀ s, probe (f ν) x s ≤ ν x * mass ν s + ν x * due (2*K) D ν x / K))) :
    debt (2*K) D (L.bind f) x ≤ debt (2*K) D L x / K ∧
    (∀ E : List (X → I), debt (2*K) E (L.bind f) x ≤
        debt (2*K) E L x + debt (2*K) D L x / K) ∧
    (∀ s, probe (L.bind f) x s ≤ probe L x s + debt (2*K) D L x / K) := by
  simp only [debt,probe,Mix.bind_avg,div_eq_mul_inv,← Mix.right,← Mix.add]
  exact ⟨Mix.lower h (fun _ e => e.1),fun E => Mix.lower h fun _ e => e.2.1 E,
    fun s => Mix.lower h fun _ e => e.2.2 s⟩
end

end Pruning
