import SpectralResidue.FivePhase
import SpectralResidue.Dual
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! The actual doubled ten-party overlap, with arbitrary column contractions. -/
namespace SpectralResidue
open Finset
open scoped BigOperators Classical

lemma fourth_mean {X : Type*} [Fintype X] [Nonempty X] (f : X → ℂ) {b : ℝ}
    (h : ∀ x, ‖f x‖ ^ 4 ≤ b) : ‖𝔼 x, f x‖ ^ 4 ≤ b := by
  have h' := first_cs (fun _ : X ↦ 1) f (by simp)
  have h'' := expect_mul_sq_le_sq_mul_sq univ (fun _ : X ↦ (1 : ℝ)) (fun x ↦ ‖f x‖ ^ 2)
  simp only [one_mul] at h'
  simp only [one_mul, one_pow, Fintype.expect_const, ← pow_mul] at h''
  rw [show 4 = 2 * 2 by decide, pow_mul]
  exact (pow_le_pow_left₀ (sq_nonneg _) h' 2).trans <|
    h''.trans <| expect_le univ_nonempty fun x _ ↦ h x

namespace Five

variable {k : ℕ} {A : Type*} [Fintype A] [AddCommGroup A] [DecidableEq A]
abbrev MatrixFamily (k : ℕ) := ZMod 5 → V k → V k → ℂ

noncomputable def syndromeAmp (L : (ZMod 5 → V k) →+ A) (M N : MatrixFamily k) : ℂ :=
  𝔼 x : V k, 𝔼 u : V k × V k, phase u.1 * ∑ y : ZMod 5 → V k, if L y = 0 then
    ∏ i, (M i (y i) (readAt i x u) * N i (y i) (readAt i x u)) else 0

theorem syndrome_bound (L : (ZMod 5 → V k) →+ A) {M N : MatrixFamily k}
    (hM : Column M) (hN : Column N) :
    ‖syndromeAmp L M N‖ ^ 4 ≤ ((5 : ℝ) ^ k)⁻¹ := by
  have he (x : V k) (u : V k × V k) :
      (∑ y : ZMod 5 → V k, if L y = 0 then
        ∏ i, (M i (y i) (readAt i x u) * N i (y i) (readAt i x u)) else 0) =
      𝔼 χ : AddChar A ℂ, ∏ i, test L M N χ i (readAt i x u) :=
    doubled_sum L M N fun i ↦ readAt i x u
  unfold syndromeAmp
  simp_rw [he, Finset.mul_expect]
  have hs (x : V k) :=
    expect_comm (univ : Finset (V k × V k)) (univ : Finset (AddChar A ℂ)) (fun u χ ↦
      phase u.1 * ∏ i, test L M N χ i (readAt i x u))
  simp_rw [hs]
  rw [expect_comm]
  exact fourth_mean _ fun χ ↦ correlation _ (test_norm L hM hN χ)

noncomputable def code (k : ℕ) : (V k × V k × V k) →+ (ZMod 5 → V k) where
  toFun x r := readAt r x.1 x.2
  map_zero' := by ext; simp [readAt]
  map_add' := by intros; ext; simp [readAt]; ring

noncomputable def amplitude (M N : MatrixFamily k) : ℂ :=
  𝔼 x : V k, 𝔼 u : V k × V k, phase u.1 * ∑ y : ZMod 5 → V k, if y ∈ (code k).range then
    ∏ i, (M i (y i) (readAt i x u) * N i (y i) (readAt i x u)) else 0

theorem ten_party {M N : MatrixFamily k} (hM : Column M) (hN : Column N) :
    ‖amplitude M N‖ ^ 4 ≤ ((5 : ℝ) ^ k)⁻¹ := by
  let K := (code k).range
  letI := Fintype.ofFinite ((ZMod 5 → V k) ⧸ K)
  simpa only [syndromeAmp, amplitude, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff,
    K] using syndrome_bound (QuotientAddGroup.mk' K) hM hN

end Five
end SpectralResidue
