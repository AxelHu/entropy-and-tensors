import SimilarityDimension.MatrixGrid

/-! The actual alternating atlas. Equal side rotations are not approximated: they are read at the start. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

variable (V : Submodule ℝ E) {k : ℕ} {c d : ℝ} {b f : ℕ}

def moving (x : W A n) (i : Entries E) := row V i (D.par x)

lemma moving_bound (x y : W A n) (i : Entries E) :
    |D.moving V x i-D.moving V y i| ≤ D.Gap x y := by
  rw [moving,moving,←map_sub]
  exact row_bound _ _ _

lemma still_bound (x y : W A n) (i : Axes E) :
    |D.still V x i-D.still V y i| ≤ D.Gap x y := by
  rw [still,still,←coord_sub,sideP,sideP,←map_sub]
  exact (coord_bound _ _).trans ((shadow_bound _ _).trans (D.gap_shift _ _))

lemma scaled_gap {j : ℕ} {x y : W A n} (he : D.color V x = D.color V y)
    (hx : ∀ i, |amp (D.moving V) j x i-amp (D.moving V) j y i| ≤ 1)
    (hy : ∀ i, |amp (D.still V) j x i-amp (D.still V) j y i| ≤ 1) :
    4^j * D.Gap x y ≤ factor E := by
  have hs := (Prod.mk.inj he).2
  rw [mul_comm,←le_div_iff₀ (by positivity),div_eq_mul_inv]
  refine param_bound V (D.par x-D.par y) (by positivity) ?_ ?_ ?_
  · intro z
    change shadow V (D.O x z-D.O y z) = 0
    rw [map_sub,sub_eq_zero]
    exact congrFun hs z
  · intro i
    have h := hx i
    rw [amp_gap,←le_inv_mul_iff₀ (by positivity),mul_one] at h
    rw [map_sub]
    exact h
  · intro i
    have h := hy i
    rw [amp_gap,←le_inv_mul_iff₀ (by positivity),mul_one] at h
    change |coord (shadow V (D.P x-D.P y)) i| ≤ _
    rw [map_sub,coord_sub]
    exact h

variable {D V} (L : D.Record V n k c b)
variable {w : ℕ → W A n → ℝ} (h : D.Wallet (factor E) w)

def atlas (L : D.Record V n k c b) (h : D.Wallet (factor E) w) :
    Atlas (W A n) (W A n) (Entries E) (Axes E) where
  μ := D.law n
  r := L.label
  pos := words_pos _ D.pos
  X := D.moving V
  Y := D.still V
  w := w
  nn := h.1
  fits j p hp hx hy := by
    have hw (x y) (e : p x = p y) : Real.sqrt (4^j * D.Gap x y) ≤ w j x + w j y := by
      have he := L.reveal _ _ (hp x y e)
      have hu := D.scaled_gap V he (hx x y e) (hy x y e)
      exact h.2 _ _ _ (Prod.mk.inj (Prod.mk.inj he).1).1
        (Prod.mk.inj (Prod.mk.inj he).1).2 hu
    constructor
    · intro x y e i
      rw [amp_gap]
      exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (D.moving_bound V x y i) (by positivity))).trans (hw x y e)
    · intro x y e i
      rw [amp_gap]
      exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (D.still_bound V x y i) (by positivity))).trans (hw x y e)

end SIFS

end SimilarityDimension
