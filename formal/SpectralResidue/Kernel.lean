import SpectralResidue.Cross
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Orthogonality in every block length, at nonzero coupling. -/
namespace SpectralResidue
open Finset
open scoped BigOperators ComplexConjugate

variable {p k : ℕ} [Fact p.Prime]
abbrev Block (p k : ℕ) := Fin k → ZMod p

noncomputable def wave (c : ZMod p) (x y : Block p k) : ℂ :=
  ZMod.stdAddChar (∑ i, c * x i * y i)

lemma zero_wave_of_ne [Fintype X] [AddCommGroup X] (f : X → ℂ) (r : ℂ) (h : r ≠ 1)
    (x : X) (hx : ∀ s, f (s+x) = r * f s) : (𝔼 s, f s) = 0 := by
  have he : (𝔼 s, f s) = r * 𝔼 s, f s := by
    rw [mul_expect]
    symm
    exact Fintype.expect_equiv (Equiv.addRight x) _ _ fun s ↦ (hx s).symm
  apply (mul_eq_zero.mp (show (r - 1) * (𝔼 s, f s) = 0 by
    rw [sub_mul, one_mul, ← he, sub_self])).resolve_left (sub_ne_zero.mpr h)

theorem orthogonal_wave {c : ZMod p} (hc : c ≠ 0) : Orthogonal (wave (k := k) c) := by
  refine ⟨fun _ _ ↦ le_of_eq <| AddChar.norm_apply _ _, ?_⟩
  intro t u htu
  obtain ⟨i,hi⟩ := Function.ne_iff.mp htu
  let x : Block p k := fun j ↦ if j = i then 1 else 0
  have he : ZMod.stdAddChar (c * t i - c * u i) ≠ 1 := by
    rw [← (ZMod.stdAddChar (N := p)).map_zero_eq_one, Ne, ZMod.injective_stdAddChar.eq_iff,
      sub_eq_zero]
    exact fun h ↦ hi (mul_left_cancel₀ hc h)
  refine zero_wave_of_ne _ _ he x fun s ↦ ?_
  have hshift (w : Block p k) : (∑ j, c * (s+x) j * w j) =
      (∑ j, c * s j * w j) + c * w i := by
    simp [x, mul_add, add_mul, sum_add_distrib]
  simp only [wave, hshift, sub_eq_add_neg, AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, map_mul]
  ring

end SpectralResidue
