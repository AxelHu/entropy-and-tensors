import PadicOverlap.Rectangle
import PadicOverlap.RootBound

/-! Entropy of a refinement from a rectangle cover of its unresolved fibres. -/
noncomputable section
namespace PadicOverlap
open Finset
open scoped Classical

namespace Law
variable {Ω K Z J : Type*} [Fintype Ω] [Fintype J]
  (μ : Law Ω) (k : Ω → K) (d : Ω → Z)

def Covers (E F : J → Finset Ω) :=
  ∀ x y, k x = k y → d x ≠ d y → ∃ j, x ∈ E j ∧ y ∈ F j

lemma cover_sum (E F : J → Finset Ω) (cover : Covers k d E F) (x : Ω) :
    μ.mass (cell k x) ≤ μ.mass (cell (finer k d) x) + ∑ j, μ.fee k (E j) (F j) x := by
  let a (j : J) (y : Ω) := if x ∈ E j ∧ y ∈ F j then μ.p y else 0
  have ha j y : 0 ≤ a j y := by unfold a; split; exact μ.nn y; exact le_rfl
  have hf j : μ.fee k (E j) (F j) x = ∑ y ∈ cell k x, a j y := by
    by_cases h : x ∈ E j
    · rw [fee, if_pos h, mass]
      simp only [a, h, true_and, ← sum_filter]
      congr 1
      ext y
      simp [and_comm]
    · simp [fee, a, h]
  have hD : cell (finer k d) x = (cell k x).filter (fun y => d x = d y) := by
    ext y
    simp [finer, eq_comm]
  simp_rw [hf]
  rw [hD, mass, mass, sum_filter, sum_comm, ← sum_add_distrib]
  refine sum_le_sum fun y hy => ?_
  by_cases hd : d x = d y
  · rw [if_pos hd]
    exact le_add_of_nonneg_right (sum_nonneg fun j _ => ha j y)
  obtain ⟨j, hE, hF⟩ := cover x y (mem_cell.mp hy).symm hd
  rw [if_neg hd, zero_add]
  exact le_trans (show μ.p y ≤ a j y by simp [a, hE, hF])
    (single_le_sum (f:=fun u => a u y) (fun i _ => ha i y) (mem_univ j))

theorem entropy_cover [Fintype Z] (E F : J → Finset Ω) (cover : Covers k d E F) :
    μ.H (finer k d) - μ.H k ≤
      2 * Real.sqrt (Fintype.card Z : ℝ) * ∑ j, Real.sqrt (μ.mass (E j) * μ.mass (F j)) := by
  rw [H_diff]
  calc
    _ ≤ ∑ x, μ.p x * (2 * ∑ j, Real.sqrt
          (μ.fee k (E j) (F j) x / μ.mass (cell (finer k d) x))) := by
      refine sum_le_sum fun x _ => ?_
      rcases (μ.nn x).eq_or_lt with hz | hp
      · simp [← hz]
      exact mul_le_mul_of_nonneg_left (log_ratio_sum
        (hp.trans_le (μ.self_le k x)) (hp.trans_le (μ.self_le (finer k d) x))
        _ (fun j => μ.fee_nn k _ _ x) (μ.cover_sum k d E F cover x)) hp.le
    _ = 2 * ∑ j, ∑ x, μ.p x * Real.sqrt
          (μ.fee k (E j) (F j) x / μ.mass (cell (finer k d) x)) := by
      rw [sum_comm (s:=univ) (t:=univ) (f:=fun (j : J) x => μ.p x * Real.sqrt
            (μ.fee k (E j) (F j) x / μ.mass (cell (finer k d) x))), mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [← mul_sum, mul_left_comm]
    _ ≤ _ := by
      rw [mul_assoc, mul_sum (a:=Real.sqrt (Fintype.card Z : ℝ))]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum fun j _ => μ.rectangle k d (E j) (F j)) zero_le_two

end Law

end PadicOverlap
