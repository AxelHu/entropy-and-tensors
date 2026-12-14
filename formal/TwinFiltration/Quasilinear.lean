import TwinFiltration.Bands
import SlidingPencil.Glue
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! A quasilinear bound for the sum of logarithmic cyclic costs,
including repetitions. Sizes in this file are in natural units. -/
namespace TwinFiltration
open LayerPacking
open BiasCompression Submodule
noncomputable section
universe u
variable {p : ℕ} {X Y Z : Type u} {W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

open SlidingPencil MixedSubstitution

variable {T : Tri X Y Z W} {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z}
variable [Finite X] [Finite Y] [Finite Z] [Finite W] [IsAddCyclic W]

theorem dyadic (hz : BoxZero T U V L) {q : ℕ}
    (c : size U V L ≤ 16*(2:ℝ)^q*Real.log 2) : Packed T (rate q * size U V L) := by
  let n := Nat.card X * Nat.card Y * Nat.card Z
  have hn : 0 < n := Nat.mul_pos (Nat.mul_pos Nat.card_pos Nat.card_pos) Nat.card_pos
  have kx : Kills X n := kill_card (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have ky : Kills Y n := kill_card (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have kz : Kills Z n := kill_card (dvd_mul_left _ _)
  refine glue_bound.{u,_} W (radius:=16*(2:ℝ)^q) (factor:=rate q)
    (by positivity) (by unfold rate;positivity) ?_ n hn kx ky kz hz c
  intro X Y Z _ _ _ _ _ _ T U V L p hp hX hY hZ hT hB
  rw [←div_le_iff₀ (lg_pos hp),←cod_size] at hB
  have he := pack_cover hp hX hY hZ (all_bands hp hX hY hZ hT hB)
  rw [cod_size,show rate q*(size U V L / Real.log p)*Real.log p =
    rate q*size U V L by have := lg_pos hp;field_simp] at he
  exact he

def rounds (s : ℝ) : ℕ := ⌈Real.logb 2 (s/(16*Real.log 2))⌉₊

def price (s : ℝ) := rate (rounds s)*s

lemma enough (s : ℝ) : s ≤ 16*(2:ℝ)^(rounds s)*Real.log 2 := by
  have a : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have b : 0 < 16*Real.log 2 := by positivity
  rw [show 16*(2:ℝ)^(rounds s)*Real.log 2 = 2^(rounds s)*(16*Real.log 2) by ring,
    ←div_le_iff₀ b]
  rcases le_or_gt (s/(16*Real.log 2)) 0 with h|h
  · exact h.trans (by positivity)
  rw [←Real.rpow_natCast,←Real.logb_le_iff_le_rpow (by norm_num) h]
  exact Nat.le_ceil _

theorem quasilinear (hz : BoxZero T U V L) {s : ℝ}
    (c : size U V L ≤ s) : Packed T (price s) :=
  (dyadic hz (c.trans (enough s))).weaken
    (mul_le_mul_of_nonneg_left c (show 0 ≤ rate (rounds s) by unfold rate;positivity))

theorem twin_from_box (hz : BoxZero T U V L) : Paid T (price (size U V L)) :=
  pay (quasilinear hz le_rfl)

theorem twin_weighted (T : Tri X Y Z W) : Paid T (price (5 * ar T)) := by
  obtain ⟨U,V,L,hz,c⟩ := zero_box T
  exact pay (quasilinear (show BoxZero T U V L from hz) c)

#print axioms twin_from_box
#print axioms twin_weighted

end
end TwinFiltration
