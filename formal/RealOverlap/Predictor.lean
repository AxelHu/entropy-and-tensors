import PadicOverlap.Denominator

/-! A coding upper bound for conditional entropy with side information. -/
noncomputable section
namespace RealOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
variable {Ω K Z : Type*} [Fintype Ω] [Fintype Z]
  (μ : Law Ω) (k : Ω → K) (d : Ω → Z)

private lemma prediction_mass (q : K → Z → ℝ) (hn : ∀ a b, 0 ≤ q a b)
    (ht : ∀ a, ∑ b, q a b ≤ 1) (y : Ω) :
    ∑ x ∈ cell k y, μ.p x / μ.mass (cell (finer k d) x) * q (k x) (d x) ≤ 1 := by
  rw [← sum_fiberwise _ d]
  refine le_trans (sum_le_sum fun z _ => ?_) (ht (k y))
  let C := (cell k y).filter fun x => d x = z
  have iden (x) (hx : x ∈ C) : cell (finer k d) x = C ∧ k x = k y ∧ d x = z := by
    obtain ⟨hk, hd⟩ := mem_filter.mp hx
    refine ⟨?_, mem_cell.mp hk, hd⟩
    ext w
    simp only [mem_cell, finer, Prod.mk.injEq, mem_filter, C, mem_cell.mp hk, hd]
  calc
    _ = ∑ x ∈ C, μ.p x / μ.mass C * q (k y) z := by
      refine sum_congr rfl fun x hx => ?_
      obtain ⟨he,hk,hd⟩ := iden x hx
      rw [he,hk,hd]
    _ = μ.mass C / μ.mass C * q (k y) z := by
      simp only [div_eq_mul_inv, ← sum_mul, mass]
    _ ≤ _ := mul_le_of_le_one_left (hn _ _) (div_self_le_one _)

/-- Any positive forecast on the observed labels upper bounds conditional entropy
by its expected log loss. The forecast need not exhaust its full unit budget. -/
theorem forecast (q : K → Z → ℝ) (hn : ∀ a b, 0 ≤ q a b)
    (ht : ∀ a, ∑ b, q a b ≤ 1) (hp : ∀ x, 0 < μ.p x → 0 < q (k x) (d x)) :
    μ.H (finer k d) - μ.H k ≤ ∑ x, μ.p x * -Real.log (q (k x) (d x)) := by
  let A (x : Ω) := μ.p x / μ.mass (cell (finer k d) x) * q (k x) (d x)
  have hsum : ∑ x, A x * μ.mass (cell k x) ≤ 1 := by
    calc
      _ = ∑ y, μ.p y * ∑ x ∈ cell k y, A x := by
        simp only [mass, mul_sum, cell, sum_filter, mul_ite, mul_zero]
        rw [sum_comm]
        refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
        rw [eq_comm (a := k y), mul_comm]
      _ ≤ ∑ y, μ.p y := sum_le_sum fun y _ =>
        mul_le_of_le_one_right (μ.nn y) (prediction_mass μ k d q hn ht y)
      _ = _ := μ.total
  rw [H_diff]
  apply le_trans (b := ∑ x, (μ.p x * -Real.log (q (k x) (d x)) +
      (A x * μ.mass (cell k x) - μ.p x)))
  · refine sum_le_sum fun x _ => ?_
    rcases (μ.nn x).eq_or_lt with hx|hx
    · simp [A, ← hx]
    have hc := hx.trans_le (μ.self_le k x)
    have hf := hx.trans_le (μ.self_le (finer k d) x)
    have hq := hp x hx
    have hm := Real.log_le_sub_one_of_pos (mul_pos (div_pos hc hf) hq)
    rw [Real.log_mul (div_pos hc hf).ne' hq.ne'] at hm
    have ha : A x * μ.mass (cell k x) =
        μ.p x * (μ.mass (cell k x) / μ.mass (cell (finer k d) x) * q (k x) (d x)) := by
      unfold A
      ring
    rw [ha]
    linarith [mul_le_mul_of_nonneg_left hm hx.le]
  · rw [sum_add_distrib, sum_sub_distrib, μ.total]
    exact add_le_of_nonpos_right (sub_nonpos.mpr hsum)

end RealOverlap
