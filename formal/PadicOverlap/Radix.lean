import PadicOverlap.Independent
import Mathlib.Data.ZMod.Basic

/-! Low-to-high addition of independent finite radix vectors, with carries. -/
noncomputable section
namespace PadicOverlap
open Finset
open scoped Classical

/-- Evaluate a radix expansion, allowing uncarried nonnegative coefficients. -/
def radix (p : ℕ) : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + p * radix p n (fun j => f (j+1))

variable {p : ℕ} [NeZero p]

lemma next_sum {n : ℕ} {f g : ℕ → ℕ} {t : ℕ} (ht : t < n)
    (h : radix p n f ≡ radix p n g [MOD p^n]) (hl : ∀ s < t, f s = g s) :
    (f t : ZMod p) = (g t : ZMod p) := by
  induction n generalizing t f g with
  | zero => exact absurd ht (Nat.not_lt_zero _)
  | succ n ih =>
    rw [pow_succ', radix, radix] at h
    cases t with
    | zero =>
      have eq := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (h.of_dvd (dvd_mul_right p _))
      simpa using eq
    | succ t =>
      have hh := hl 0 (Nat.succ_pos _)
      rw [hh] at h
      exact ih (f := fun j => f (j+1)) (g := fun j => g (j+1)) (Nat.lt_of_succ_lt_succ ht)
        (Nat.ModEq.mul_left_cancel' (NeZero.ne p) (Nat.ModEq.add_left_cancel
          (Nat.ModEq.refl _) h))
        fun j hj => hl (j+1) (Nat.succ_lt_succ hj)

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

omit [NeZero p] [DecidableEq ι] in
lemma radix_sum (n : ℕ) (f : ι → ℕ → ℕ) :
    ∑ i, radix p n (f i) = radix p n (fun j => ∑ i, f i j) := by
  induction n generalizing f with
  | zero => simp [radix]
  | succ n ih =>
    simp only [radix, sum_add_distrib, ← mul_sum]
    rw [ih (fun i j => f i (j+1))]

namespace Law
variable {α : ι → Type*} [∀ i, Fintype (α i)]
  (μ : ∀ i, Law (α i)) (d g : ∀ i, ℕ → α i → κ → ZMod p)

/-- The sum of the packed vectors in the finite group modulo p^n. -/
def packSum (n : ℕ) (x : ∀ i, α i) (k : κ) : ZMod (p^n) :=
  ∑ i, (radix p n (fun j => (d i j (x i) k).val) : ZMod (p^n))

omit [Fintype κ] [DecidableEq ι] [∀ i, Fintype (α i)] in
lemma pack_preserves (n : ℕ) : preserves d (packSum d n) n := by
  intro t ht x y he hl
  funext k
  have eq := congrFun he k
  unfold packSum at eq
  rw [← Nat.cast_sum, ← Nat.cast_sum, radix_sum, radix_sum,
    ZMod.natCast_eq_natCast_iff] at eq
  have h := next_sum ht eq (by
    intro j hj
    exact sum_congr rfl fun i _ => by rw [hl j hj i])
  simpa [sum_apply] using h

theorem radix_loss (n : ℕ) (readable_d : readable d n) (causal : predictable d g n) :
    (∑ i, (μ i).H id) - (joint μ).H (packSum d n) ≤
      coeff ι (κ → ZMod p) * ∑ t ∈ range n, ∑ i, ∑ j, pair (errors μ d g t) i j :=
  independent_loss μ d g _ n readable_d (pack_preserves _ _) causal

end Law

end PadicOverlap
