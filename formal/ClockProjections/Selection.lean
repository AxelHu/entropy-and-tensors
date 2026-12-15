import ClockProjections.Price

/-! Reading several clocks together: a single pairwise split valid at many starting times, with explicit exponents and exception bounds. -/

noncomputable section
namespace ClockProjections
open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

theorem select {x : ℕ → Row ι} {a b : ι} {Ω : Finset ℕ} {Q δ : ℝ} {N : ℕ}
    {d : ℕ → ℕ → Row ι} {U : Finset (Row ι)} {Λ : ℕ → Finset (Row ι)}
    {L R : ℕ → ℕ}
    (hN : Ω ⊆ range N) (hq : 2 ≤ Q) (hc : (Fintype.card ι : ℝ) ≤ Q)
    (hx : ∀ t ∈ Ω, Small (x t) Q) (ha : ∀ t ∈ Ω, 1 ≤ Q * ‖x t a‖)
    (hU : ∀ u ∈ U, Small u Q) (hd : 0 ≤ δ)
    (hD : ∀ j < Fintype.card ι, ∀ w ∈ Λ j, Small w Q)
    (hL : ∀ j < Fintype.card ι, 0 < L j)
    (hprod : ∀ j < Fintype.card ι, ∀ t ∈ Ω, ∀ s ∈ Ω,
       t < s → s < t + L j → d t s ∈ Λ j ∧ x s = d t s * x t)
    (hne : ∀ j < Fintype.card ι, ∀ t ∈ Ω, (Near a b Q d Ω (L j) t).card ≤ R j)
    (hδ : ceiling Q (Fintype.card ι) ^ 8 * δ ≤ 1)
    (hgood : bill U Λ (price N L R) (Fintype.card ι) < Ω.card) :
    ∃ S : Finset ι, Separates S a b ∧
      Ω.card ≤ bill U Λ (price N L R) (Fintype.card ι) + 2^Fintype.card ι *
        (Ω.filter (fun t => Works a b U δ (3/Q) (x t) S)).card := by
  apply common_cut _ hgood
  rw [← loss_eq_bill]
  exact interval_transport hN hq hc hx ha hU hd hD hL hprod hne hδ

end ClockProjections
