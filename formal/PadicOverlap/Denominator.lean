import PadicOverlap.Cell

/-! The expected reciprocal size of a child within a cell. -/
noncomputable section
namespace PadicOverlap
open Finset
open scoped Classical

namespace Law
variable {Ω K Z : Type*} [Fintype Ω] [Fintype Z]
    (μ : Law Ω) (k : Ω → K) (d : Ω → Z)

def finer {Ω K Z : Type*} (k : Ω → K) (d : Ω → Z) (x : Ω) := (k x, d x)

lemma normalize_cell (y : Ω) :
    (∑ x ∈ cell k y, μ.p x / μ.mass (cell (finer k d) x)) ≤ (Fintype.card Z : ℝ) := by
  rw [← sum_fiberwise _ d]
  apply le_trans (b := ∑ _z : Z, (1 : ℝ))
  · refine sum_le_sum fun z _ => ?_
    let C := (cell k y).filter fun x => d x = z
    have ident (x) (hx : x ∈ C) : cell (finer k d) x = C := by
      obtain ⟨hk, hd⟩ := mem_filter.mp hx
      ext w
      simp only [mem_cell, finer, Prod.mk.injEq, mem_filter, C, mem_cell.mp hk, hd]
    change ∑ x ∈ C, μ.p x / μ.mass (cell (finer k d) x) ≤ _
    calc
      _ = ∑ x ∈ C, μ.p x / μ.mass C :=
          sum_congr rfl fun x hx => by rw [ident x hx]
      _ = μ.mass C / μ.mass C := by simp only [div_eq_mul_inv, ← sum_mul, mass]
      _ ≤ 1 := div_self_le_one _
  · simp

lemma normalized_sum (F : Finset Ω) :
    (∑ x, (μ.p x / μ.mass (cell (finer k d) x)) * μ.mass (F ∩ cell k x))
            ≤ μ.mass F * Fintype.card Z := by
  calc
    _ = ∑ x, ∑ y ∈ F, if k x = k y then
          μ.p x / μ.mass (cell (finer k d) x) * μ.p y else 0 := by
      refine sum_congr rfl fun x _ => ?_
      unfold mass
      rw [mul_sum, ← sum_filter]
      congr 1
      ext y
      simp [eq_comm]
    _ = ∑ y ∈ F, μ.p y * ∑ x ∈ cell k y, μ.p x / μ.mass (cell (finer k d) x) := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_filter, ← sum_mul, mul_comm]
      rfl
    _ ≤ ∑ y ∈ F, μ.p y * Fintype.card Z := by
      exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
        (μ.normalize_cell k d y) (μ.nn y)
    _ = _ := by rw [← sum_mul]; rfl

end Law

end PadicOverlap
