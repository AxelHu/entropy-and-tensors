import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import BiasSpectrum.Base

/-! Superdiagonal filtration of a full matrix ring, with no division by a factorial. -/
noncomputable section
namespace WordSpectrum
open BiasSpectrum Set Filter Topology
open scoped BigOperators Classical Ordinal

abbrev Square (k : ℕ) (R : Type) := Matrix (Fin (k+1)) (Fin (k+1)) R

variable {k a b : ℕ} {R : Type} [Ring R] {U V : Square k R}

def Band (a : ℕ) (U : Square k R) := ∀ i j, j.val < i.val+a → U i j = 0

lemma band_zero (a k : ℕ) (R : Type) [Ring R] : Band a (0 : Square k R) :=
  fun _ _ _ => rfl

lemma Band.down (h : Band a U) (hab : b ≤ a) : Band b U :=
  fun i j hj => h i j (by omega)

lemma Band.add (h : Band a U) (h' : Band a V) : Band a (U+V) := by
  intro i j hj
  rw [Matrix.add_apply,h i j hj,h' i j hj,zero_add]

lemma Band.sub (h : Band a U) (h' : Band a V) : Band a (U-V) := by
  intro i j hj
  rw [Matrix.sub_apply,h i j hj,h' i j hj,sub_zero]

lemma Band.mul (h : Band a U) (h' : Band b V) : Band (a+b) (U*V) := by
  intro i j hj
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro t _
  by_cases ht : t.val < i.val + a
  · rw [h i t ht,zero_mul]
  · rw [h' t j (by omega),mul_zero]

lemma Band.stop (h : Band (k+1) U) : U = 0 := by
  ext i j
  exact h i j (by omega)

lemma Band.nilpotent (h : Band 1 U) : IsNilpotent U := by
  have hi (n : ℕ) : Band n (U^n) := by
    induction n with
    | zero =>
      intro i j hj
      have hne : i ≠ j := by intro e;subst j;omega
      rw [pow_zero,Matrix.one_apply,if_neg hne]
    | succ n ih => rw [pow_succ];exact ih.mul h
  exact ⟨k+1,(hi _).stop⟩

end WordSpectrum
