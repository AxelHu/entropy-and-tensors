import PadicOverlap.Product
import PadicOverlap.Masks

/-! Independent random schedules: expected multiway pair cost. -/
noncomputable section
namespace PadicOverlap
open Finset
open scoped Classical

namespace Law
variable {B ι : Type*} [Fintype B] [Fintype ι] [DecidableEq ι] (ν : Law B)

def iid (ι : Type*) [Fintype ι] [DecidableEq ι] (ν : Law B) : Law (ι → B) :=
  joint (α := fun _ : ι => B) (fun _ => ν)

lemma iid_one (f : B → ℝ) (i : ι) :
    ∑ x, (iid ι ν).p x * f (x i) = ∑ b, ν.p b * f b :=
  expect_at (α := fun _ : ι => B) (fun _ => ν) (fun _ => f) i

lemma iid_two (f : B → ℝ) (i j : ι) (hne : i ≠ j) :
    ∑ x, (iid ι ν).p x * (f (x i) * f (x j)) = (∑ b, ν.p b * f b)^2 := by
  let g (k : ι) (b : B) :=
    (if i = k then f b else 1) * (if j = k then f b else 1)
  let u := ∑ b, ν.p b * f b
  have h := product_test (α := fun _ : ι => B) (fun _ => ν) g
  have hw (x : ι → B) : ∏ k, g k (x k) = f (x i) * f (x j) := by
    simp only [g, prod_mul_distrib, Fintype.prod_ite_eq]
  have hc (k : ι) : ∑ a, ν.p a * g k a =
      (if i = k then u else 1) * (if j = k then u else 1) := by
    by_cases hi : i = k
    · simp [g, hi, show j ≠ k from fun hj => hne (hi.trans hj.symm), u]
    by_cases hj : j = k
    · simp [g, hi, hj, u]
    simp [g, hi, hj, total]
  simp_rw [hw, hc] at h
  rw [prod_mul_distrib, Fintype.prod_ite_eq, Fintype.prod_ite_eq, ← sq] at h
  exact h

lemma iid_pair (f : B → ℝ) (hn : ∀ b, 0 ≤ f b) (i j : ι) :
    ∑ x, (iid ι ν).p x * pair (fun a => f (x a)) i j ≤
      (∑ b, ν.p b * Real.sqrt (f b))^2 := by
  by_cases hij : i = j
  · simp [pair, hij, sq_nonneg]
  · simp only [pair, if_neg hij, Real.sqrt_mul (hn _)]
    exact (ν.iid_two (fun b => Real.sqrt (f b)) i j hij).le

theorem iid_cost (ι : Type*) [Fintype ι] [DecidableEq ι] (e : ℕ → B → ℝ)
    (A : ℕ → Finset B) (n : ℕ) (δ M ε : ℝ)
    (hn : ∀ t b, 0 ≤ e t b) (hd : 0 ≤ δ)
    (sparse : ∀ t < n, ν.mass (A t) ≤ δ)
    (total_error : ∑ t ∈ range n, ∑ b, ν.p b * e t b ≤ M)
    (outside : ∑ t ∈ range n, ∑ b ∈ (A t)ᶜ, ν.p b * e t b ≤ ε) :
    ∑ x, (iid ι ν).p x * (∑ t ∈ range n, ∑ i, ∑ j, pair (fun a => e t (x a)) i j)
      ≤ (Fintype.card ι : ℝ)^2 * (2*δ*M + 2*ε) := by
  simp only [mul_sum]
  rw [sum_comm]
  have hh (t) : (∑ x, ∑ i, ∑ j, (iid ι ν).p x * pair (fun a => e t (x a)) i j)
      ≤ (Fintype.card ι : ℝ)^2 * (∑ b, ν.p b * Real.sqrt (e t b))^2 := by
    rw [sum_comm]
    apply le_trans (b := ∑ _i : ι, ∑ _j : ι, (∑ b, ν.p b * Real.sqrt (e t b))^2)
    · refine sum_le_sum fun i _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun j _ => ν.iid_pair _ (hn t) i j
    · simp [sq, mul_assoc]
  apply le_trans (sum_le_sum fun t _ => hh t)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (ν.overlap_sparse e A n δ M ε hn hd sparse total_error outside) (sq_nonneg _)

end Law

end PadicOverlap
