import DiagonalDimension.PacketFee
import DiagonalDimension.Schedule

/-! A strict gap and excess exact entropy would force linear advances in every long history. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

lemma pay_event {Ω : Type*} [Fintype Ω] (μ : Law Ω) (s : Finset Ω) (f : Ω → ℝ)
    (b c : ℝ) (h : ∀ x, b ≤ f x) (he : ∀ x ∈ s, b+c ≤ f x) :
    b + c * μ.mass s ≤ mean μ f := by
  rw [mass_indicator,←mean_left,←mean_const μ b,←mean_add]
  refine mean_mono _ fun x => ?_
  by_cases hx : x ∈ s
  · simpa [hx] using he x hx
  · simpa [hx] using h x

universe u v w
variable {A : Type u} {I : Type w} {J : Type v} [Fintype A] [Fintype I] [Fintype J] [DecidableEq J] {t : ℕ}

namespace DIFS
variable (D : DIFS A I) (S : Finset I) (ε : ℝ) (B : Bundle t J)

def toll := D.cost + (Fintype.card I:ℝ) * penalty 2 + (fee I 2 + D.cost)

theorem advance {η δ : ℝ} (hm : η ≤ (D.law t).mass (D.heavy S ε B))
    (hd : 0 < δ) (hε : 0 < ε) (hc : ε^2 * (Fintype.card I:ℝ) ≤ 1)
    {k n : ℕ} (hg : Grows.{u,v,u,w} D S k n δ ε (1 / ((Fintype.card I:ℝ) + 1))) :
    D.F S t + (D.F S n + η*δ*n - D.toll) ≤ D.F S (t+(n+k)) := by
  let c := fee I 2 + D.cost
  have hn : 0 ≤ c := add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num)))
    D.cost_nn
  let f x := D.N S (D.noiseLaw S ε B x) (D.noise S ε B x) (n+k)
  have h : D.F S n - c + δ*n*(D.law t).mass (D.heavy S ε B) ≤ D.averaged S ε B (n+k) := by
    refine pay_event (D.law t) (D.heavy S ε B) f _ _ ?_ ?_
    · intro x
      have h₁ := D.N_floor S (D.noiseLaw S ε B x) (D.noise S ε B x) n
      have h₂ := D.N_right S (D.noiseLaw S ε B x) (D.noise S ε B x) n k
      unfold f c
      linarith only [h₁,h₂,D.F_nn S k]
    · intro x hx
      exact (add_le_add_left (sub_le_self _ hn) _).trans (D.tick S ε B hε hc x hx hg)
  have he := mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ δ*n)
  unfold toll
  unfold c at h
  linarith only [h,he,D.packet_fee S ε B hε (n+k)]

open Filter Topology

theorem possible_advance {M : ℕ} (hr : D.Regime M)
    (sep : D.Separate) (hS : D.Strict S) (hs : 0 < D.surplus S) :
    ∃ k : ℕ, ∃ β : ℝ, 0 < β ∧ ∀ᶠ n : ℕ in atTop, ∀ᶠ l : ℕ in atTop,
      D.F S l + (D.F S n + β*n - D.toll) ≤ D.F S (l+(n+k)) := by
  obtain ⟨η,hη,hb⟩ := D.disjoint_sampling S hr hs
  obtain ⟨k,δ,hδ,hg⟩ := growth.{u,w,u,0} D S sep hS
  refine ⟨k,η*δ,by positivity,?_⟩
  filter_upwards [hg (1 / ((Fintype.card I:ℝ) + 1)) (by positivity)] with n h
  obtain ⟨e,he,he'⟩ := h
  let d := (Fintype.card I:ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  let b := min e (1/(d+1))
  have hp : 0 < b := by unfold b;positivity
  have h₁ : b * (d+1) ≤ 1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have h₂ : b ≤ 1 := by nlinarith
  have h₃ : b^2 * d ≤ 1 := by
    have hbd : b*d ≤ 1 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hbd hp.le]
  filter_upwards [hb b hp h₃] with l hl
  obtain ⟨R,inst,P,hm⟩ := hl
  refine D.advance S b P hm hδ hp h₃ ?_
  intro Γ J _ _ _ ν Y ht
  exact he' ν Y (fun j x y hx hy i => (ht j x y hx hy i).trans (min_le_left _ _))

end DIFS

end DiagonalDimension
