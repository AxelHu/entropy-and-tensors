import MarkedComplexity.Phase
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace MarkedComplexity
open Finset
open scoped BigOperators ComplexConjugate

variable {X H : Type*} [AddCommGroup X] [AddCommGroup H]

def Small (g : X → ℂ) : Prop := ∀ x, ‖g x‖ ≤ 1

noncomputable def diff (h : X) (g : X → ℂ) : X → ℂ := fun x ↦ g x * conj (g (x+h))

lemma Small.diff {g : X → ℂ} (hg : Small g) (h : X) : Small (diff h g) := by
  intro x
  rw [MarkedComplexity.diff, norm_mul, RCLike.norm_conj]
  exact mul_le_one₀ (hg _) (norm_nonneg _) (hg _)

lemma diff_mul (h : X) (g f : X → ℂ) :
    diff h (fun x ↦ g x * f x) = fun x ↦ diff h g x * diff h f x := by
  ext x
  simp only [diff, map_mul]
  ring

def Fixed (v : H →+ X) (g : X → ℂ) : Prop := ∀ x h, g (x + v h) = g x

lemma Fixed.diff {v : H →+ X} {g : X → ℂ} (hg : Fixed v g) (u : X) : Fixed v (diff u g) := by
  intro x h
  simp only [MarkedComplexity.diff, hg x h, add_right_comm x (v h) u, hg (x+u) h]

variable [Fintype X] [Fintype H]

lemma diagonal (v : H →+ X) (f : X → ℂ) :
    (𝔼 x, ((‖𝔼 h, f (x + v h)‖ ^ 2 : ℝ) : ℂ)) =
      𝔼 h, 𝔼 x, diff (v h) f x := by
  have hpair (g : H → ℂ) :
      ((‖𝔼 h, g h‖ ^ 2 : ℝ) : ℂ) = 𝔼 a, 𝔼 b, g a * conj (g b) := by
    rw [Complex.sq_norm, ← Complex.mul_conj, ← Fintype.expect_mul_expect]
    simp [Fintype.expect_eq_sum_div_card, map_sum]
  simp_rw [hpair]
  rw [expect_comm]
  conv_rhs => rw [← Fintype.expect_const (ι := H) (𝔼 h, 𝔼 x, diff (v h) f x)]
  apply expect_congr rfl
  intro a _
  rw [expect_comm]
  apply Fintype.expect_equiv (Equiv.subRight a)
  intro b
  apply Fintype.expect_equiv (Equiv.addRight (v a))
  intro x
  simp [diff, add_assoc, add_comm (v a)]

lemma compact_cs (v : H →+ X) {g : X → ℂ} (hg : Small g) (hg' : Fixed v g)
    (f : X → ℂ) :
    ‖𝔼 x, g x * f x‖ ^ 2 ≤ ‖𝔼 h, 𝔼 x, diff (v h) f x‖ := by
  let G : X → ℂ := fun x ↦ 𝔼 h, f (x + v h)
  have he : (𝔼 x, g x * f x) = 𝔼 x, g x * G x := by
    unfold G
    simp_rw [mul_expect]
    rw [expect_comm]
    conv_lhs => rw [← Fintype.expect_const (ι := H) (𝔼 x, g x * f x)]
    refine expect_congr rfl fun h _ ↦ ?_
    symm
    exact Fintype.expect_equiv (Equiv.addRight (v h)) _ _ fun x ↦ by
      simp [hg' x h]
  rw [he, ← diagonal, ← Complex.ofReal_expect, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (expect_nonneg fun x _ ↦ sq_nonneg _)]
  have h : ‖𝔼 x, g x * G x‖ ≤ 𝔼 x, ‖G x‖ := by
    refine (RCLike.norm_expect_le (K := ℂ)).trans <| expect_le_expect fun x _ ↦ ?_
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hg x)
  have c := expect_mul_sq_le_sq_mul_sq univ (fun _ : X ↦ (1 : ℝ)) (fun x ↦ ‖G x‖)
  simp only [one_mul, one_pow, Fintype.expect_const] at c
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans c

end MarkedComplexity
