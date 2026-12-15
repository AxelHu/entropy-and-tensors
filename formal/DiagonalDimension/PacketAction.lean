import DiagonalDimension.SlotSpread
import DiagonalDimension.Selector

/-! A word is a mixture of translates of sums of independent, uniformly small increments. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I J : Type*} [Fintype A] [Fintype I] [Fintype J] [DecidableEq J] {t : ℕ}

namespace DIFS
variable (D : DIFS A I) (S : Finset I) (ε : ℝ) (B : Bundle t J)

def active (x : W A t) := packet (D.weight S ε B x) univ

def pieces := masked (D.active S ε B) (D.increment S B)

def noise (x : W A t) := tally (D.pieces S ε B x) univ

def noiseLaw (x : W A t) := joint (D.draw S ε B x)

omit [Fintype J] [DecidableEq J] in
lemma stable : Stable (D.law t) (D.draw S ε B) (D.swapIn B) D.L (D.P S) (D.increment S B) where
  average := D.draw_mean S ε B
  fixed _ _ _ h := D.L_colors (draw_colors h).1
  effect _ _ _ h := (draw_colors h).2
  same _ _ _ h := (draw_stable h).1
  apart _ _ _ h := draw_apart h

theorem packet_mixture (f : (I → ℝ) → (I → ℝ) → ℝ) :
    mean (D.law t) (fun x => mean (D.noiseLaw S ε B x)
      (fun y => f (D.L x) (D.P S x + D.noise S ε B x y))) =
    mean (D.law t) (fun x => f (D.L x) (D.P S x)) := by
  have he := (D.stable S ε B).select (D.active S ε B)
    (fun i x z h => by unfold active; rw [(draw_stable h).2])
  exact he.mix univ f

lemma pieces_tiny (hε : 0 < ε) (x : W A t) :
    Tiny (D.draw S ε B x) (D.pieces S ε B x) ε := by
  intro j u v hu hv i
  unfold pieces masked
  split
  · exact D.increment_tiny S ε B hε x j u v hu hv i
  · simpa using hε.le

lemma noise_zero (x : W A t) (z : J → W A t) {i : I} (hi : i ∉ S) :
    D.noise S ε B x z i = 0 := by
  unfold noise tally
  rw [sum_apply]
  refine sum_eq_zero fun j _ => ?_
  unfold pieces masked
  split
  · exact D.increment_support S B _ _ _ hi
  · rfl

lemma noise_trace (hε : 0 < ε) (x : W A t) :
    ∑ i, axisV (D.noiseLaw S ε B x) (D.noise S ε B x) i =
    ∑ j ∈ D.active S ε B x, D.weight S ε B x j := by
  have h i : axisV (D.noiseLaw S ε B x) (D.noise S ε B x) i =
      ∑ j, axisV (D.draw S ε B x j) (D.pieces S ε B x j) i := by
    simpa only [axisV,noiseLaw,noise,tally,sum_apply] using
      spread_tally (D.draw S ε B x) (fun j y => D.pieces S ε B x j y i) univ
  simp_rw [h]
  rw [sum_comm]
  have he (s : Finset J) : univ.filter (· ∈ s) = s := by ext; simp
  conv_rhs => rw [←he (D.active S ε B x),sum_filter]
  refine sum_congr rfl fun j _ => ?_
  unfold pieces masked
  split
  · exact D.increment_spread S ε B hε x j
  · simp [axisV,spread]

end DIFS

end DiagonalDimension
