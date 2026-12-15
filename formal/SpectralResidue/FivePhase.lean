import SpectralResidue.FiveShift

/-! The second coefficient carries a nonlocal quadratic phase. -/
namespace SpectralResidue.Five
open Finset
open scoped BigOperators ComplexConjugate

variable {k : ℕ}
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

noncomputable def phase (x : V k) : ℂ := ZMod.stdAddChar (∑ i, (x i)^2)

lemma phase_split (w : PairSpace k) :
    Split (wave 6) (fun s t ↦ phase (shift s t w).2.1.1 *
      conj (phase (shift s t w).2.2.1)) := by
  let a := w.2.1.1
  let b := w.2.2.1
  let P (s : V k) := ∑ i, ((a i + s i)^2 - (b i + 2*s i)^2)
  let Q (t : V k) := ∑ i, ((a i - t i)^2 - (b i - 2*t i)^2 - (a i)^2 + (b i)^2)
  refine ⟨fun s ↦ ZMod.stdAddChar (P s), fun t ↦ ZMod.stdAddChar (Q t),
    fun _ ↦ le_of_eq <| AddChar.norm_apply _ _, fun _ ↦ le_of_eq <| AddChar.norm_apply _ _, ?_⟩
  intro s t
  dsimp only [wave, phase]
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul,
    ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
  congr 1
  dsimp only [P, Q]
  rw [← sub_eq_add_neg, ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  simp [shift, a, b]
  ring

noncomputable def residual (f : ZMod 5 → V k → ℂ) (x : V k) (u : V k × V k) : ℂ :=
  phase u.1 * ∏ r ∈ univ.erase 0, f r (readAt r x u)

lemma tests_split (f : ZMod 5 → V k → ℂ) (hf : ∀ r y, ‖f r y‖ ≤ 1) (w : PairSpace k) :
    Split (wave 6) (fun s t ↦ paired (residual f) (shift s t w)) := by
  have h₁ := (phase_split w).mul_prod (univ.erase (0 : ZMod 5)) (fun r s t ↦
    f r (readAt r (shift s t w).1 (shift s t w).2.1))
    fun r hr ↦ left_axis (f r) (hf r) w r (mem_erase.mp hr).1
  have h₂ := h₁.mul_prod (univ.erase (0 : ZMod 5)) (fun r s t ↦
    conj (f r (readAt r (shift s t w).1 (shift s t w).2.2)))
    fun r hr ↦ right_axis (f r) (hf r) w r (mem_erase.mp hr).1
  convert h₂ using 1
  funext s t
  simp only [paired, residual, map_mul, map_prod]
  ring

theorem correlation (f : ZMod 5 → V k → ℂ) (hf : ∀ r y, ‖f r y‖ ≤ 1) :
    ‖𝔼 x, 𝔼 u : V k × V k, phase u.1 * ∏ r, f r (readAt r x u)‖ ^ 4 ≤
      ((5 : ℝ) ^ k)⁻¹ := by
  have h := fourth_power (f 0) (hf 0) (residual f) shift
    (wave 6) (orthogonal_wave (by decide : (6 : ZMod 5) ≠ 0)) (tests_split f hf)
  have he (x : V k) (u : V k × V k) : phase u.1 * ∏ r, f r (readAt r x u) =
      f 0 x * residual f x u := by
    rw [← mul_prod_erase _ _ (mem_univ (0 : ZMod 5)), residual]
    have h0 : readAt 0 x u = x := by ext; simp [readAt]
    rw [h0]; ring
  simp_rw [he]
  simpa [V, Block, Fintype.card_fun, ZMod.card] using h

end SpectralResidue.Five
