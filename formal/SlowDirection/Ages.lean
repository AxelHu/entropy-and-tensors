import SlowDirection.Maps
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Chronological composition and its two geometric error budgets. -/
noncomputable section
namespace SlowDirection
open Finset
open scoped Classical

/-- Age zero is the most recent site, so later factors act first.
Fill unused ages with zero changes. -/
def changes (U V Q : ℕ → ℝ) (p : ℝ × ℝ) : ℕ → ℝ × ℝ
  | 0 => p
  | n+1 => Map.step (U n) (V n) (Q n) (changes U V Q p n)

lemma changes_x (U V Q : ℕ → ℝ) (p : ℝ × ℝ) (n : ℕ) :
    (changes U V Q p n).1 = p.1 + ∑ j ∈ range n, U j := by
  induction n with
  | zero => simp [changes]
  | succ n ih => simp only [changes,Map.step,ih,sum_range_succ,add_assoc]

lemma geo_cap {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1) (n : ℕ) :
    (∑ j ∈ range n, θ^j) ≤ 1/(1-θ) := by
  rw [le_div_iff₀ (by linarith : 0 < 1-θ)]
  linarith [geom_sum_mul θ n,pow_nonneg hθ n]

lemma weighted_identity (θ : ℝ) (n : ℕ) :
    (∑ j ∈ range n, θ^j * (j:ℝ)) * (1-θ)^2 +
      θ^n * (n*(1-θ) + θ) = θ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,pow_succ]
    push_cast
    linear_combination ih

lemma weighted_cap {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1) (n : ℕ) :
    (∑ j ∈ range n, θ^j * (j:ℝ)) ≤ θ/(1-θ)^2 := by
  rw [le_div_iff₀ (pow_pos (by linarith : 0 < 1-θ) _)]
  have h : 0 ≤ 1-θ := by linarith
  linarith [weighted_identity θ n,
    show 0 ≤ θ^n * (n*(1-θ) + θ) by positivity]

theorem ordered_cap {θ r : ℝ} (hθ : 0 ≤ θ) (hθ' : θ < 1) (hr : 0 ≤ r)
    {U Q : ℕ → ℝ} (V : ℕ → ℝ)
    (hu : ∀ j, |U j| ≤ r) (hq : ∀ j, |Q j| ≤ r*θ^j)
    (p : ℝ × ℝ) (n : ℕ) :
    |∑ j ∈ range n, Q j| ≤ r/(1-θ) ∧
    |(changes U V Q p n).2 - (p.2 + (∑ j ∈ range n, V j) +
       (∑ j ∈ range n, Q j)*p.1)| ≤ r^2*θ/(1-θ)^2 := by
  constructor
  · refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_sum (s := range n) fun j _ => hq j).trans ?_
    rw [← mul_sum]
    simpa [mul_div_assoc] using mul_le_mul_of_nonneg_left (geo_cap hθ hθ' n) hr
  have hx (m : ℕ) : |∑ j ∈ range m, U j| ≤ m*r := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa using sum_le_sum (s := range m) (fun j _ => hu j)
  suffices he : |(changes U V Q p n).2 - (p.2 + (∑ j ∈ range n, V j) +
       (∑ j ∈ range n, Q j)*p.1)| ≤ r^2 * ∑ j ∈ range n, θ^j * (j:ℝ) by
    rw [mul_div_assoc]
    exact he.trans (mul_le_mul_of_nonneg_left (weighted_cap hθ hθ' n) (sq_nonneg r))
  induction n with
  | zero => simp [changes]
  | succ n ih =>
    simp only [changes,Map.step,changes_x,sum_range_succ]
    rw [show (changes U V Q p n).2 + V n + Q n*(p.1 + ∑ j ∈ range n, U j) -
          (p.2 + ((∑ j ∈ range n, V j)+V n) +
           ((∑ j ∈ range n, Q j)+Q n)*p.1) =
        ((changes U V Q p n).2-(p.2 + (∑ j ∈ range n, V j) +
           (∑ j ∈ range n, Q j)*p.1))+Q n*(∑ j ∈ range n, U j) by ring,
        mul_add]
    refine (abs_add_le _ _).trans (add_le_add ih ?_)
    rw [abs_mul]
    convert mul_le_mul (hq n) (hx n) (abs_nonneg _) (by positivity) using 1
    ring

end SlowDirection
