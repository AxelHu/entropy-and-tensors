import SpectralResidue.Average
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! Character expansion of an arbitrary linear syndrome and the doubled column estimate. -/
namespace SpectralResidue
open Finset
open scoped BigOperators

variable {I A Y B : Type*} [Fintype I] [DecidableEq I]
  [AddCommGroup A] [Fintype A] [DecidableEq A] [AddCommGroup Y] [Fintype Y]

lemma char_average (x : A) :
    (𝔼 χ : AddChar A ℂ, χ x) = if x = 0 then 1 else 0 := by
  rw [Fintype.expect_eq_sum_div_card, AddChar.sum_apply_eq_ite, AddChar.card_eq]
  split
  · exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  · exact zero_div _

omit [Fintype A] [DecidableEq A] [Fintype Y] in
lemma expand_char (χ : AddChar A ℂ) (L : (I → Y) →+ A) (x : I → Y) :
    χ (L x) = ∏ i, χ (L (Pi.single i (x i))) := by
  have ht (s : Finset I) : χ (L (∑ i ∈ s, Pi.single i (x i))) =
      ∏ i ∈ s, χ (L (Pi.single i (x i))) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih => rw [sum_insert hi, map_add, AddChar.map_add_eq_mul,
        prod_insert hi, ih]
  simpa only [Finset.univ_sum_single] using ht univ

noncomputable def test (L : (I → Y) →+ A) (M N : I → Y → B → ℂ)
    (χ : AddChar A ℂ) (i : I) (b : B) : ℂ :=
  ∑ y, χ (L (Pi.single i y)) * (M i y b * N i y b)

def Column (M : I → Y → B → ℂ) : Prop := ∀ i b, (∑ y, ‖M i y b‖ ^ 2) ≤ 1

omit [Fintype I] [DecidableEq A] in
lemma test_norm (L : (I → Y) →+ A) {M N : I → Y → B → ℂ} (hM : Column M) (hN : Column N)
    (χ : AddChar A ℂ) (i : I) (b : B) : ‖test L M N χ i b‖ ≤ 1 := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, AddChar.norm_apply, one_mul]
  have h := (sum_mul_sq_le_sq_mul_sq univ (fun y ↦ ‖M i y b‖) (fun y ↦ ‖N i y b‖)).trans
    (mul_le_one₀ (hM i b) (sum_nonneg fun _ _ ↦ sq_nonneg _) (hN i b))
  nlinarith

lemma doubled_sum (L : (I → Y) →+ A) (M N : I → Y → B → ℂ) (x : I → B) :
    (∑ y : I → Y, if L y = 0 then ∏ i, (M i (y i) (x i) * N i (y i) (x i)) else 0) =
    𝔼 χ : AddChar A ℂ, ∏ i, test L M N χ i (x i) := by
  simp only [test, Fintype.prod_sum]
  rw [expect_sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  simp only [prod_mul_distrib, ← expand_char, ← expect_mul, char_average]
  split <;> simp

end SpectralResidue
