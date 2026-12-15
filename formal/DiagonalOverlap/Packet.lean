import DiagonalOverlap.History

/-! A common finite-history theorem for all the band scores. -/
noncomputable section
namespace DiagonalOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

variable {I A ι : Type*} [Fintype I] [DecidableEq I] [Fintype A]
  [Fintype ι] [DecidableEq ι] [Nonempty ι] {m n : ι → ℕ} [∀ i, NeZero (n i)]

/-- Each band may use a different block length. The fresh test sums are
bounded uniformly on paths, not just on average. The score of a realized
candidate may depend on all earlier times in the backwards ordering. -/
theorem history_packet (t : ι → I → ℕ) (μ : I → Law A)
    (Z : ∀ i, Candidate (m i) (n i) → (I → A) → ℝ)
    (v : Trial m n I A → Item m n → ℝ)
    {d c C r : ℝ} (hd : 0 ≤ d) (hc : 0 < c) (hC : 0 < C) (hr : 0 ≤ r)
    (hz : ∀ i j w, 0 ≤ Z i j w) (hu : ∀ i j w, Z i j w ≤ d)
    (past : ∀ i j w z, (∀ k, t i k < age j + n i → w k = z k) → Z i j w = Z i j z)
    (lower : ∀ i w, c * n i / 2 ≤ pathTotal μ (window (t i)) (Z i) w)
    (upper : ∀ i w, pathTotal μ (window (t i)) (Z i) w ≤ C * n i)
    (enough : 1 ≤ r * (Fintype.card ι * (c/4) / 2))
    (cap : ∀ x j, j ∈ tests m n x.1 → v x j ≤ 1)
    (compare : ∀ x i j, takeAge j (x.1 i) ≠ 0 → r * Z i j x.2 ≤ v x ⟨i,j⟩) :
    (c/4)^2/(4*(d*C/2 + 2*C^2)) ≤ (trials m n μ).mass (success v (fun x => tests m n x.1)) := by
  have hm (i : ι) := window_moments (t i) μ (Z i) d c C hd hC.le (hz i) (hu i)
    (past i) (lower i) (upper i)
  refine packet_probability (c := c/4) (C := d*C/2 + 2*C^2) (r := r)
    (trials m n μ) (scores m n Z) v (fun x => tests m n x.1)
    (by positivity : 0 ≤ c/4) (by positivity : 0 < d*C/2 + 2*C^2) hr ?_ ?_ enough cap (trace_lower Z v r compare)
  · intro i
    exact (hm i).1.trans_eq (trial_test Z μ id i).symm
  · intro i
    rw [trial_test Z μ (· ^ 2) i]
    exact (hm i).2

end DiagonalOverlap
