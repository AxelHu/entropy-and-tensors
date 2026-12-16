import Pruning.Debt

/-! Update one tree while preserving the caps already in force. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

open scoped Classical
variable {I X : Type} [Fintype I] [Fintype X]

structure Clean (A : ℝ) (μ : X → ℝ) (L : Mix (X → ℝ)) : Prop where
  good : L.all (Good μ)
  gain : L.all (fun ν => ∀ x, ν x ≤ A * μ x)
  mean : ∀ x, L.avg (fun ν => ν x) = μ x

theorem update {B A : ℝ} (hb : 1 ≤ B) {K b : ℕ} (hk : 0 < (K : ℝ))
    (hK : (b : ℝ) ≤ K * B) (D : List (X → I)) {μ : X → ℝ}
    (hp : ∀ x, 0 ≤ μ x) (hw : width b D μ)
    {L : Mix (X → ℝ)} (hL : Clean A μ L) (n : ℕ) (wn : L.all (width (2*K) (D.take n))) :
    ∃ R : Mix (X → ℝ), Clean (B*A) μ R ∧ R.all (width (2*K) (D.take (n+1))) ∧
      (∀ E : List (X → I), L.all (width (2*K) E) → R.all (width (2*K) E)) ∧
      ∀ x, debt (2*K) D R x ≤ debt (2*K) D L x / K ∧
        (∀ E : List (X → I), debt (2*K) E R x ≤ debt (2*K) E L x + debt (2*K) D L x / K) ∧
        (∀ s, probe R x s ≤ probe L x s + debt (2*K) D L x / K) := by
  let P (ν : X → ℝ) := Good μ ν ∧ width (2*K) (D.take n) ν
  have h (ν : X → ℝ) : ∃ V : Mix (X → ℝ), P ν →
      Pulse B (fun x => due (2*K) D ν x / K) ν V ∧
      V.all (fun ρ => (∀ x, due (2*K) D ρ x ≤ due (2*K) D ν x / K) ∧
         width (2*K) (D.take (n+1)) ρ) := by
    by_cases e : P ν
    · obtain ⟨V,q,w⟩ := peel hb hk hK D (fun x => (e.1 x).1)
        (width_mono hw hp e.1) n e.2
      exact ⟨V,fun _ => ⟨q,w⟩⟩
    exact ⟨.sure ν,fun f => False.elim (e f)⟩
  choose f hf using h
  have w : L.all P := Mix.join hL.good wn
  refine ⟨L.bind f,⟨?_,?_,?_⟩,?_,?_,?_⟩
  · exact Mix.comp w fun ν hν => Mix.mono (hf ν hν).1.good (fun _ hy => hν.1.trans hy)
  · refine Mix.comp (Mix.join w hL.gain) fun ν hν => ?_
    apply Mix.mono (hf ν hν.1).1.gain
    intro ρ e x
    rw [mul_assoc]
    exact (e x).trans (mul_le_mul_of_nonneg_left (hν.2 x) (zero_le_one.trans hb))
  · intro x
    rw [Mix.bind_avg,← hL.mean x]
    exact Mix.cong w fun ν hν => (hf ν hν).1.mean x
  · exact Mix.comp w fun ν hν => Mix.mono (hf ν hν).2 fun _ e => e.2
  · intro E hw'
    exact Mix.comp (Mix.join w hw') fun ν e => Mix.mono (hf ν e.1).1.good
      (fun _ hy => width_mono e.2 (fun x => (e.1.1 x).1) hy)
  · intro x
    apply ledger D L f x
    exact Mix.mono w fun ν e => debts D (fun y => (e.1 y).1) (hf ν e).1
      (Mix.mono (hf ν e).2 (fun _ hρ => hρ.1)) x

end Pruning
