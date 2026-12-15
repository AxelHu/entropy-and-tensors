import DiagonalDimension.Resample

/-! One proposed update fixes the entire product of sampling laws and the whole vector of scores. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

variable {A I J : Type*} [Fintype A] [Fintype I] {t : ℕ}

namespace DIFS
variable (D : DIFS A I) (S : Finset I) (ε : ℝ) (B : Bundle t J)

def swapIn (i : J) (x z : W A t) := update (B.a i) (B.n i) x (D.block (B.a i) (B.n i) z)

def increment (x : W A t) (i : J) (z : W A t) :=
  (D.P S (D.block (B.a i) (B.n i) z) - D.P S (D.block (B.a i) (B.n i) x))/D.past x (B.a i)

variable {D S ε B} {x z : W A t} {i : J}

lemma draw_colors (h : 0 < (D.draw S ε B x i).p z) :
    D.colors (D.swapIn B i x z) = D.colors x ∧
      D.P S (D.swapIn B i x z) = D.P S x + D.increment S B x i z := by
  have he := (D.draw_maps S ε B x i).positive h
  exact D.update_result S (B.fit i) x _ (D.sampled_pos S ε _ he).1

lemma draw_stable (h : 0 < (D.draw S ε B x i).p z) :
    D.draw S ε B (D.swapIn B i x z) = D.draw S ε B x ∧
    D.weight S ε B (D.swapIn B i x z) = D.weight S ε B x := by
  have hp := D.past_colors (draw_colors h).1
  have he := (D.draw_maps S ε B x i).positive h
  constructor <;> funext j
  · unfold draw propAt
    rw [hp]
    by_cases hh : j = i
    · subst j
      rw [swapIn,D.read_update (B.fit i),D.sampled_eq S ε _ he]
    rw [swapIn,D.block_away (B.apart i j (Ne.symm hh))]
  · unfold weight charge
    rw [hp]
    by_cases hh : j = i
    · subst j
      rw [swapIn,D.read_update (B.fit i),D.score_sampled S ε _ he]
    rw [swapIn,D.block_away (B.apart i j (Ne.symm hh))]

lemma draw_apart (h : 0 < (D.draw S ε B x i).p z) (j : J) (hj : j ≠ i) :
    D.increment S B (D.swapIn B i x z) j = D.increment S B x j := by
  funext w
  unfold increment
  rw [D.past_colors (draw_colors h).1,swapIn,D.block_away (B.apart i j hj.symm)]

end DIFS

end DiagonalDimension
