import Pruning.Trade

/-! The reciprocal-deficit estimate and the stronger integer envelope. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

variable {I X J : Type} [Fintype I] [Fintype X] [Fintype J] [DecidableEq I]

theorem harmonic
    (D : J → List (X → I)) (b : J → ℕ) (B : J → ℝ) (K : ℕ) (q : ℝ)
    (hk : 0 < (K : ℝ)) (hb : ∀ j, 1 ≤ B j) (hK : ∀ j, (b j : ℝ) ≤ K * B j)
    (hq : q = 2 * Fintype.card J / K) (h0 : 0 < q) (hc : q + q ≤ 1)
    (μ : X → ℝ) (hp : ∀ x, 0 ≤ μ x) (hm : mass μ univ = 1)
    (hw : ∀ j, profile (b j) (D j) μ) :
    ∃ (Ω : Type) (_ : Fintype Ω) (p : Ω → ℝ) (v : Ω → X → ℝ),
      (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧
      (∀ i, Good μ (v i) ∧ ∀ j, profile (2*K) (D j) (v i)) ∧
      (∀ x, ∑ i, p i * v i x = μ x) ∧
      (∀ x s (t : ℕ), ∑ i, p i * (v i x * mass (v i) s)
        ≤ μ x * ((∏ j, B j)^t * mass μ s + q^t)) ∧
      (∀ a : ℝ, 0 < a → q ≤ (q / ∏ j, B j)^a →
        ∀ x s, q * ∑ i, p i * (v i x * mass (v i) s) ≤ 2 * μ x * (mass μ s)^a) := by
  obtain ⟨L,hL,mean,t⟩ := envelope hb hk hK D hp hm
    (fun j => (profile_iff hp _).mp (hw j)) hq hc
  obtain ⟨Ω,iΩ,p,v,hp',sp,sel,eq⟩ := Mix.flatten hL
  refine ⟨Ω,iΩ,p,v,hp',sp,?_,?_,?_,?_⟩
  · intro i
    refine ⟨(sel i).1,fun j => ?_⟩
    exact (profile_iff (fun x => ((sel i).1 x).1) _).mpr ((sel i).2 j)
  · intro x
    rw [← eq (fun ν => ν x)]
    exact mean x
  · intro x s u
    rw [← eq (fun ν => ν x * mass ν s)]
    exact t x s u
  intro a ha he x s
  rw [← eq (fun ν => ν x * mass ν s)]
  exact power_bound hp hm (Mix.mono hL fun _ h => h.1)
    (one_le_prod (fun j _ => hb j)) h0 (by linarith) ha he x s (t x s)

end Pruning
