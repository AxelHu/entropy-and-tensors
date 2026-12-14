import SlidingPencil.Budget

/-! Weighted Eberhard expansions for finite cyclic targets. -/
namespace SlidingPencil
open LayerPacking
open BiasCompression Submodule
noncomputable section
universe u
variable {p : ℕ} {X Y Z : Type u} {W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]

variable {T : Tri X Y Z W} {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z}
variable [Finite X] [Finite Y] [Finite Z] [Finite W] [IsAddCyclic W]

theorem packed (hz : BoxZero T U V L) : Packed T (price (size U V L)) := by
  have h₀ := size_nonneg U V L
  have h₂ : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨d,du,dl⟩ := threshold_choice (le_max_left 1 (size U V L / Real.log 2))
  let n := Nat.card X * Nat.card Y * Nat.card Z
  have hn : 0 < n := Nat.mul_pos (Nat.mul_pos Nat.card_pos Nat.card_pos) Nat.card_pos
  have kx : Kills X n := kill_card (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have ky : Kills Y n := kill_card (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
  have kz : Kills Z n := kill_card (dvd_mul_left _ _)
  have c := (div_le_iff₀ h₂).mp ((le_max_right _ _).trans du)
  apply (glue n hn d kx ky kz hz c).weaken
  exact mul_le_mul_of_nonneg_right (by linarith) h₀

theorem from_box (hz : BoxZero T U V L) : Paid T (price (size U V L)) := pay (packed hz)

theorem weighted (T : Tri X Y Z W) : Paid T (price (5 * ar T)) := by
  obtain ⟨U,V,L,hz,c⟩ := zero_box T
  exact pay ((packed (show BoxZero T U V L from hz)).weaken
    (price_mono (size_nonneg U V L) c))

#print axioms from_box
#print axioms weighted

end
end SlidingPencil
