import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite laws and deterministic observations, with natural logarithms. -/
noncomputable section
namespace PadicOverlap
open Finset
open scoped Classical

variable {Ω K L : Type*} [Fintype Ω]

structure Law (Ω : Type*) [Fintype Ω] where
  p : Ω → ℝ
  nn : ∀ x, 0 ≤ p x
  total : ∑ x, p x = 1

namespace Law
variable (μ : Law Ω)

/-- Mass of an event. -/
def mass (E : Finset Ω) := ∑ x ∈ E, μ.p x

def cell (key : Ω → K) (x : Ω) := univ.filter fun y => key y = key x

/-- Shannon entropy of the deterministic observation. -/
def H (key : Ω → K) := -∑ x, μ.p x * Real.log (μ.mass (cell key x))

lemma mass_nn (E : Finset Ω) : 0 ≤ μ.mass E := sum_nonneg fun x _ => μ.nn x

@[simp] lemma mass_univ : μ.mass univ = 1 := μ.total

@[simp] lemma mass_empty : μ.mass ∅ = 0 := sum_empty

@[simp] lemma mem_cell {key : Ω → K} {x y : Ω} : y ∈ cell key x ↔ key y = key x := by
  simp [cell]

lemma cell_eq {key : Ω → K} {x y : Ω} (h : key y = key x) :
    cell key y = cell key x := by
  ext
  simp [h]

lemma self_le (key : Ω → K) (x : Ω) : μ.p x ≤ μ.mass (cell key x) :=
  single_le_sum (fun y _ => μ.nn y) (mem_cell.mpr rfl)

lemma H_congr {key : Ω → K} {tag : Ω → L}
    (eq : ∀ x y, key x = key y ↔ tag x = tag y) : μ.H key = μ.H tag := by
  have hc : cell key = cell tag := by
    funext x
    ext y
    simp only [mem_cell, eq]
  simp only [H, hc]

lemma H_inj {key : Ω → K} (inj : Function.Injective key) : μ.H key = μ.H id :=
  μ.H_congr fun _ _ => inj.eq_iff

lemma H_diff (key : Ω → K) (tag : Ω → L) :
    μ.H tag - μ.H key =
    ∑ x, μ.p x * Real.log (μ.mass (cell key x) / μ.mass (cell tag x)) := by
  rw [H, H, neg_sub_neg, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  rcases (μ.nn x).eq_or_lt with hz | hp
  · simp [← hz]
  · rw [Real.log_div (hp.trans_le (μ.self_le key x)).ne'
      (hp.trans_le (μ.self_le tag x)).ne', mul_sub]

end Law

end PadicOverlap
