import SlidingPencil.Exchange
import LayerPacking.Complete

/-! Sum the square-root band bounds up to the crossover, then use the
quadratic-over-height bound above it. -/
namespace SlidingPencil
open LayerPacking
open BiasCompression Submodule
noncomputable section
variable {p : ℕ} {X Y Z W : Type*} [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [AddCommGroup W]


lemma amortize (n : ℕ) : 96*(n:ℝ)^2+24*n ≤ 128*2^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    match n with
    | 0 | 1 | 2 => norm_num
    | n+3 =>
      rw [pow_succ (2:ℝ) (n+3)];push_cast at *
      linarith [sq_nonneg (n:ℝ),Nat.cast_nonneg (α:=ℝ) n]

lemma exchange_cost {n B : ℕ} (c : B ≤ 2^(3*n)) :
    ((272*2^n+n*(8*((6*n+1:ℕ):ℝ)+3))*(B:ℝ) +
      (n*((8*((6*n+1:ℕ):ℝ)+5)*B) + 32*(B:ℝ)^2/2^(2*n) -
        32*(B:ℝ)^2/2^(2*n+n))) ≤ 432*(B:ℝ)*2^n := by
  have h : (B:ℝ) ≤ 2^n * 2^(2*n) := by
    rw [←pow_add,show n+2*n=3*n by omega]
    exact_mod_cast c
  have e : 32*(B:ℝ)^2/2^(2*n) ≤ 32*(B:ℝ)*2^n := by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^(2*n))]
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) B)]
  push_cast
  linarith [mul_le_mul_of_nonneg_right (amortize n) (Nat.cast_nonneg (α:=ℝ) B),
    show (0:ℝ) ≤ 32*(B:ℝ)^2/2^(2*n+n) by positivity]

variable [Finite X] [Finite Y] [Finite Z] [Finite W] [IsAddCyclic W]
variable {T : Tri X Y Z W} {U : Submodule ℤ X} {V : Submodule ℤ Y} {L : Submodule ℤ Z}

lemma exchange_low (hp : p.Prime) (hX : Primary p X) (hY : Primary p Y) (hz : BoxZero T U V L)
    {B : ℕ} (c : cod p U + cod p V + cod p L ≤ B)
    {h : ℕ} (hh : (B:ℝ)^2 < (2:ℝ)^h) (n : ℕ) :
    Cover p T (fun t => t < 4 * 2^(2*n) ∧ t < B)
      ((272*2^n+n*(8*(h:ℝ)+3))*(B:ℝ)) := by
  induction n with
  | zero =>
    apply (low_cover hp hz c 4).weaken
    · intro t ht;simpa using ht.1
    · push_cast;linarith [Nat.cast_nonneg (α:=ℝ) B]
  | succ n ih =>
    have g := exchange hp hX hY hz c (2^n) hh
    rw [←pow_mul,mul_comm n 2] at g
    apply ih.join g
    · intro t ht
      rw [show 2*(n+1) = 2*n+2 by omega,pow_add] at ht
      omega
    · push_cast
      rw [pow_succ (2:ℝ) n]
      linarith
end
end SlidingPencil
