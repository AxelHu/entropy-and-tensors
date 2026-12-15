import DiagonalOverlap.Window
import DiagonalOverlap.Selection

/-! Unequal bands sharing one history: the joint law and selected variances. -/
noncomputable section
namespace DiagonalOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

variable {I A ι : Type*} [Fintype I] [DecidableEq I] [Fintype A]
  [Fintype ι] [DecidableEq ι] (m n : ι → ℕ)

abbrev Schedule := ∀ i, Choice (m i) (n i)
abbrev Item := Σ i, Candidate (m i) (n i)
abbrev Trial (I A : Type*) := Schedule m n × (I → A)

def tests (s : Schedule m n) : Finset (Item m n) :=
  univ.filter fun j => takeAge j.2 (s j.1) ≠ 0

def scores (Z : ∀ i, Candidate (m i) (n i) → (I → A) → ℝ) (i : ι)
    (x : Trial m n I A) := band (Z i) (x.1 i, x.2)

def trials [∀ i, NeZero (n i)] (μ : I → Law A) : Law (Trial m n I A) :=
  indep (joint (α := fun i => Choice (m i) (n i)) (fun i => pickLaw (m i) (n i))) (joint μ)

variable {m n} (Z : ∀ i, Candidate (m i) (n i) → (I → A) → ℝ)

lemma trial_test [∀ i, NeZero (n i)] (μ : I → Law A) (F : ℝ → ℝ) (i : ι) :
    mean (trials m n μ) (fun x => F (scores m n Z i x)) =
    mean (bandLaw (m i) (n i) (joint μ)) (fun x => F (band (Z i) x)) := by
  unfold trials bandLaw scores
  rw [mean_indep _ _ (fun (s : Schedule m n) w => F (band (Z i) (s i, w))),
    mean_indep _ _ (fun s w => F (band (Z i) (s, w)))]
  exact expect_at (α := fun i => Choice (m i) (n i))
    (fun i => pickLaw (m i) (n i))
    (fun j s => mean (joint μ) (fun w => F (band (Z j) (s, w)))) i

omit [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq ι] in
lemma selected_total (x : Trial m n I A) :
    stack (scores m n Z) x = ∑ j ∈ tests m n x.1, Z j.1 j.2 x.2 := by
  rw [tests, sum_filter, Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rcases takeAge_values j (x.1 i) with h|h <;> simp [h]

omit [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq ι] in
lemma trace_lower (v : Trial m n I A → Item m n → ℝ) (r : ℝ)
    (compare : ∀ x i j, takeAge j (x.1 i) ≠ 0 → r * Z i j x.2 ≤ v x ⟨i,j⟩)
    (x : Trial m n I A) : r * stack (scores m n Z) x ≤ ∑ j ∈ tests m n x.1, v x j := by
  rw [selected_total, mul_sum]
  exact sum_le_sum (fun j hj => compare x j.1 j.2 (mem_filter.mp hj).2)

omit [DecidableEq I] [DecidableEq ι] in
theorem all_disjoint (t : ι → I → ℕ)
    (apart : ∀ i k, i ≠ k → ∀ (j : Candidate (m i) (n i)) (l : Candidate (m k) (n k)),
      Disjoint (window (t i) j) (window (t k) l)) (s : Schedule m n)
    (j l : Item m n) (hj : j ∈ tests m n s) (hl : l ∈ tests m n s) (hne : j ≠ l) :
    Disjoint (window (t j.1) j.2) (window (t l.1) l.2) := by
  rcases j with ⟨i,j⟩
  rcases l with ⟨k,l⟩
  by_cases h : i = k
  · subst k
    exact selected_disjoint (t i) j l (s i) (fun e => hne (by rw [e]))
      (mem_filter.mp hj).2 (mem_filter.mp hl).2
  · exact apart i k h j l

end DiagonalOverlap
