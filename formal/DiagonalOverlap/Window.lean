import DiagonalOverlap.Band

/-! Age windows on an arbitrary finite independent history. -/
noncomputable section
namespace DiagonalOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

variable {I A : Type*} [Fintype I] [Fintype A]
  {m n : ℕ} (t : I → ℕ)

/-- Several coordinates may be recorded at the same time, for instance
a letter and the independent shift of a test grid. -/
def window (j : Candidate m n) := univ.filter fun i => age j ≤ t i ∧ t i < age j + n

lemma separate {i j : Candidate m n} (h : later i j) :
    Disjoint (window t i) (window t j) := by
  refine disjoint_left.mpr (fun k hi hj => ?_)
  have hi' := (mem_filter.mp hi).2.2
  have hj' := (mem_filter.mp hj).2.1
  exact hi'.not_ge (le_trans h hj')

theorem selected_disjoint (i j : Candidate m n) (s : Choice m n) (h : i ≠ j)
    (hi : takeAge i s ≠ 0) (hj : takeAge j s ≠ 0) :
    Disjoint (window t i) (window t j) := by
  rcases disjoint_choices i j s h hi hj with e|e
  · exact separate t e
  · exact (separate t e).symm

/-- Bounds for one path of fresh test blocks transfer to a sample of
disjoint windows in the actual history. -/
theorem window_moments [DecidableEq I] [NeZero n] (μ : I → Law A) (Z : Candidate m n → (I → A) → ℝ)
    (d c C : ℝ) (hd : 0 ≤ d) (hc : 0 ≤ C)
    (hz : ∀ j w, 0 ≤ Z j w) (hu : ∀ j w, Z j w ≤ d)
    (past : ∀ j w z, (∀ k, t k < age j + n → w k = z k) → Z j w = Z j z)
    (lower : ∀ w, c * n / 2 ≤ pathTotal μ (window t) Z w)
    (upper : ∀ w, pathTotal μ (window t) Z w ≤ C * n) :
    c/4 ≤ mean (bandLaw m n (joint μ)) (band Z) ∧
    mean (bandLaw m n (joint μ)) (fun x => (band Z x)^2) ≤ d*C/2 + 2*C^2 := by
  refine band_moments μ (window t) Z d c C hd hc hz hu ?_ lower upper
  intro i j h w z
  refine past i _ _ (fun k hk => ?_)
  have hn : k ∉ window t j := fun hk' => hk.not_ge (le_trans h (mem_filter.mp hk').2.1)
  simp [refresh, hn]

end DiagonalOverlap
