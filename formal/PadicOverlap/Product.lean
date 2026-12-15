import PadicOverlap.Mistakes

/-! Product laws, cylinder probabilities, and one-coordinate expectations. -/
noncomputable section
namespace PadicOverlap
open Finset
open scoped Classical

namespace Law
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {α : ι → Type*} [∀ i, Fintype (α i)] (μ : ∀ i, Law (α i))

def joint : Law (∀ i, α i) where
  p x := ∏ i, (μ i).p (x i)
  nn x := prod_nonneg fun i _ => (μ i).nn _
  total := by rw [← Fintype.prod_sum]; simp only [total, prod_const_one]

lemma product_test (f : ∀ i, α i → ℝ) :
    ∑ x, (joint μ).p x * ∏ i, f i (x i) =
      ∏ i, ∑ a, (μ i).p a * f i a := by
  simp only [joint, Fintype.prod_sum, prod_mul_distrib]

lemma expect_at (f : ∀ i, α i → ℝ) (i : ι) :
    ∑ x, (joint μ).p x * f i (x i) = ∑ a, (μ i).p a * f i a := by
  have h := product_test μ (fun j a => if i = j then f j a else 1)
  simp only [Fintype.prod_ite_eq] at h
  rw [h, prod_eq_single i]
  · simp
  · intro j _ hn
    simp [hn.symm, total]
  · simp

def cylinder (E : ∀ i, Finset (α i)) (i : ι) :=
  univ.filter fun x : ∀ j, α j => x i ∈ E i

variable (E : ∀ i, Finset (α i))

lemma cylinder_mass (i : ι) : (joint μ).mass (cylinder E i) = (μ i).mass (E i) := by
  have h := expect_at μ (fun j a => if a ∈ E j then 1 else 0) i
  simpa [mass, cylinder, sum_filter, mul_ite] using h

theorem independent_cylinders : (joint μ).Apart (cylinder E) := by
  intro i j hne
  rw [cylinder_mass, cylinder_mass]
  let ind (a : ι) (x : α a) : ℝ := if x ∈ E a then 1 else 0
  let g (k : ι) (x : α k) :=
    (if i = k then ind k x else 1) * (if j = k then ind k x else 1)
  have h := product_test μ g
  have hw (x : ∀ b, α b) : ∏ k, g k (x k) = ind i (x i) * ind j (x j) := by
    simp only [g, prod_mul_distrib, Fintype.prod_ite_eq]
  have hc (k : ι) : ∑ a, (μ k).p a * g k a =
      (if i = k then (μ k).mass (E k) else 1) * (if j = k then (μ k).mass (E k) else 1) := by
    by_cases hi : i = k
    · simp [g, hi, show j ≠ k from fun hj => hne (hi.trans hj.symm), ind, mass, mul_ite]
    by_cases hj : j = k
    · simp [g, hi, hj, ind, mass, mul_ite]
    simp [g, hi, hj, total]
  simp_rw [hw, hc] at h
  rw [prod_mul_distrib, Fintype.prod_ite_eq, Fintype.prod_ite_eq] at h
  apply le_of_eq
  rw [← h]
  unfold mass
  trans ∑ x ∈ univ.filter (fun x : ∀ b, α b => x i ∈ E i ∧ x j ∈ E j), (joint μ).p x
  · refine sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp [cylinder]
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hi : x i ∈ E i <;> by_cases hj : x j ∈ E j <;> simp [ind, hi, hj]

end Law

end PadicOverlap
