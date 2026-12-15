import ClockProjections

/-! Two audit statements in standard mathematical data, without library definitions. -/

noncomputable section
open Finset
open scoped Classical

namespace ReadingCheck

variable {ι : Type*} [Fintype ι] {a b : ι}
    {Ω : Finset ℕ} {Q δ : ℝ} {N : ℕ}
    {x : ℕ → ι → ℂ} {d : ℕ → ℕ → ι → ℂ}
    {U : Finset (ι → ℂ)} {Λ : ℕ → Finset (ι → ℂ)}
    {L R : ℕ → ℕ}

def bill (U : Finset (ι → ℂ)) (Λ : ℕ → Finset (ι → ℂ)) (N : ℕ) (L R : ℕ → ℕ) : ℕ :=
  ∑ j ∈ range (Fintype.card ι), ((N/L j + 1) * (R j + 1)) *
    ∏ k ∈ (range (Fintype.card ι)).filter (j < ·),
      (U.card + (Λ k).card * Fintype.card ι) * Fintype.card ι

def works (a b : ι) (U : Finset (ι → ℂ)) (Q δ : ℝ) (x : ι → ℂ) (S : Finset ι) : Prop :=
  (a ∈ S ∧ b ∉ S) ∧ ∀ u ∈ U, ‖∑ i, u i * x i‖ ≤ δ →
    ‖∑ i, u i * (if i ∈ S then x i else 0)‖ ≤ 3/Q

variable
    (hN : Ω ⊆ range N) (hq : 2 ≤ Q) (hc : (Fintype.card ι : ℝ) ≤ Q)
    (hx : ∀ t ∈ Ω, ∀ i, ‖x t i‖ ≤ Q) (ha : ∀ t ∈ Ω, 1 ≤ Q * ‖x t a‖)
    (hU : ∀ u ∈ U, ∀ i, ‖u i‖ ≤ Q) (hd : 0 ≤ δ)
    (hD : ∀ j < Fintype.card ι, ∀ w ∈ Λ j, ∀ i, ‖w i‖ ≤ Q)
    (hL : ∀ j < Fintype.card ι, 0 < L j)
    (hprod : ∀ j < Fintype.card ι, ∀ t ∈ Ω, ∀ s ∈ Ω,
       t < s → s < t + L j → d t s ∈ Λ j ∧ x s = d t s * x t)
    (hne : ∀ j < Fintype.card ι, ∀ t ∈ Ω,
      (Ω.filter (fun s => t < s ∧ s < t + L j ∧ Q * ‖d t s a - d t s b‖ < 1)).card ≤ R j)
    (hδ : (Q^(13^Fintype.card ι : ℕ)) ^ 8 * δ ≤ 1)

include hN hq hc hx ha hU hd hD hL hprod hne hδ

theorem all_but :
    (Ω.filter (fun t => ¬ ∃ S, works a b U Q δ (x t) S)).card ≤ bill U Λ N L R := by
  have h := ClockProjections.interval_transport (a:=a) (b:=b) (d:=d) (L:=L) (R:=R)
    (Λ:=Λ) (x:=x) (U:=U) hN hq hc hx ha hU hd hD hL hprod hne hδ
  rw [ClockProjections.loss_eq_bill] at h
  refine le_trans (card_le_card ?_) h
  intro t ht
  obtain ⟨ht,hn⟩ := mem_filter.mp ht
  refine mem_filter.mpr ⟨ht,?_⟩
  rintro ⟨S,hs,hr⟩
  exact hn ⟨S,hs,hr⟩

theorem common (hgood : bill U Λ N L R < Ω.card) :
    ∃ S : Finset ι, (a ∈ S ∧ b ∉ S) ∧
      Ω.card ≤ bill U Λ N L R + 2^Fintype.card ι *
        (Ω.filter (fun t => works a b U Q δ (x t) S)).card :=
  ClockProjections.select (a:=a) (b:=b) (d:=d) (L:=L) (R:=R)
    (Λ:=Λ) (x:=x) (U:=U) hN hq hc hx ha hU hd hD hL hprod hne hδ hgood

#print axioms all_but
#print axioms common
end ReadingCheck
