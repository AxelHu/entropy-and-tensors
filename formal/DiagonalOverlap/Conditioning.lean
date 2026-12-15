import DiagonalOverlap.Exposure

/-! Coordinate independence and unchanged cells after the final adaptive reveal. -/
noncomputable section
namespace DiagonalOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

variable {J : Type*} [Fintype J] [DecidableEq J]
  {A L B : J → Type*} [∀ j, Fintype (A j)]
  (μ : ∀ i, Law (A i)) (lin : ∀ j, A j → L j)
  (grid : (∀ j, L j) → ∀ j, A j → B j)
  (keep : (∀ j, L j) → (∀ j, B j) → Finset J)

lemma factor_on_fiber (x : ∀ i, A i) (f : ∀ i, A i → ℝ) :
    ∑ y ∈ cell (reveal lin grid keep) x, (joint μ).p y * ∏ i, f i (y i) =
    ∏ i, ∑ z ∈ localSet lin grid keep x i, (μ i).p z * f i z := by
  let g (i : J) (z : A i) := if z ∈ localSet lin grid keep x i then f i z else 0
  have h := product_test μ g
  simp only [g, prod_ite_zero, mem_univ, forall_const, mul_ite, mul_zero,
    ← reveal_iff lin grid keep] at h
  have hf (i : J) : (univ.filter fun z => z ∈ localSet lin grid keep x i) =
      localSet lin grid keep x i := by ext; simp
  simp only [← sum_filter, hf] at h
  refine Eq.trans ?_ h
  refine sum_congr ?_ (fun _ _ => rfl)
  ext y
  simp only [mem_cell, mem_filter, mem_univ, true_and]

theorem exposed_mass (x : ∀ i, A i) :
    (joint μ).mass (cell (reveal lin grid keep) x) =
      ∏ i, (μ i).mass (localSet lin grid keep x i) := by
  simpa [mass] using factor_on_fiber μ lin grid keep x (fun _ _ => 1)

/-- At each positive-mass report the conditional expectation of every
product test factors. The ratio identity also holds under Lean's
zero-denominator convention when the report has mass zero. -/
theorem conditional_independence (x : ∀ i, A i) (f : ∀ i, A i → ℝ) :
    (∑ y ∈ cell (reveal lin grid keep) x, (joint μ).p y * ∏ i, f i (y i)) /
      (joint μ).mass (cell (reveal lin grid keep) x) =
    ∏ i, (∑ z ∈ localSet lin grid keep x i, (μ i).p z * f i z) /
        (μ i).mass (localSet lin grid keep x i) := by
  rw [factor_on_fiber, exposed_mass, prod_div_distrib]

omit [Fintype J] [DecidableEq J] in
theorem retained_cell (x : ∀ i, A i) (j : J) (hj : j ∈ kept lin grid keep x) :
    localSet lin grid keep x j = univ.filter fun y =>
      lin j y = lin j (x j) ∧ grid (readL lin x) j y = grid (readL lin x) j (x j) := by
  simp [localSet,hj]

end DiagonalOverlap
