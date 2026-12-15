import MarkedComplexity.Phase

namespace MarkedComplexity
open Finset
open scoped BigOperators ComplexConjugate

def polar {n : ℕ} (a b : Word n) : ZMod 8 := ∑ i, 4 * bit (a i * b i)

lemma flip : ∀ x a b : F, 2 * bit x + -(2 * bit (x+a)) + -(2 * bit (x+b)) +
    2 * bit (x+a+b) = 4 * bit (a*b) := by decide +kernel

lemma pol_add : ∀ a b c : F,
    4 * bit (a * (b+c)) = 4 * bit (a*b) + 4 * bit (a*c) := by decide +kernel

variable {n : ℕ}

theorem polar_add (a b c : Word n) : polar a (b+c) = polar a b + polar a c := by
  simp only [polar, Pi.add_apply, pol_add, sum_add_distrib]

theorem derivative (x a b : Word n) :
    main x * conj (main (x+a)) * conj (main (x+b)) * main (x+a+b) =
      ZMod.stdAddChar (polar a b) := by
  simp only [main, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  congr 1
  simp only [wt, mul_sum, ← sum_neg_distrib, ← sum_add_distrib, Pi.add_apply, flip, polar]

lemma polar_test {a : Word n} (ha : a ≠ 0) : ∃ b, polar a b ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  refine ⟨fun j ↦ if j = i then 1 else 0, ?_⟩
  unfold polar
  rw [sum_eq_single i]
  · have h : ∀ z : F, z ≠ 0 → 4 * bit z ≠ 0 := by decide
    simpa using h _ hi
  · intro j _ hji
    simp [hji, bit]
  · simp

theorem cancel {a : Word n} (ha : a ≠ 0) :
    (𝔼 b, ZMod.stdAddChar (polar a b)) = 0 := by
  obtain ⟨c,hc⟩ := polar_test ha
  have hr : ZMod.stdAddChar (polar a c) ≠ 1 := by
    rw [← (ZMod.stdAddChar (N := 8)).map_zero_eq_one, Ne, ZMod.injective_stdAddChar.eq_iff]
    exact hc
  let f : Word n → ℂ := fun b ↦ ZMod.stdAddChar (polar a b)
  have he : (𝔼 b, f b) * ZMod.stdAddChar (polar a c) = 𝔼 b, f b := by
    rw [expect_mul]
    exact Fintype.expect_equiv (Equiv.addRight c) _ _ fun b ↦ by
      simp [f, polar_add, AddChar.map_add_eq_mul]
  apply (mul_eq_zero.mp (show (𝔼 b, f b) * (ZMod.stdAddChar (polar a c) - 1) = 0 by
    rw [mul_sub, he, mul_one, sub_self])).resolve_right (sub_ne_zero.mpr hr)

end MarkedComplexity
