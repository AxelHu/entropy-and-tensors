import SecondTransition.Rows
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

noncomputable section
namespace SecondTransition
open FactorialThreshold Finset
open scoped Classical

variable {w x e d p u B b β δ : ℝ} {h : ℕ}

/-- A finite ordered profile; the actual newly spanned fraction
is d, the residual fraction already in the span is e. -/
structure Profile (I : Finset ℕ) where
  step : ℝ
  w : ℕ → ℝ
  x : ℕ → ℝ
  d : ℕ → ℝ
  e : ℕ → ℝ
  step_pos : 0 < step
  w0 : ∀ i ∈ I, 0 ≤ w i
  wx : ∀ i ∈ I, w i ≤ x i
  d0 : ∀ i ∈ I, 0 ≤ d i
  e0 : ∀ i ∈ I, 0 ≤ e i
  total : ∀ i ∈ I, d i + e i = 1-x i
  order : ∀ i ∈ I, ∀ j ∈ I, i < j → w j ≤ w i

namespace Profile

variable {I : Finset ℕ} (P : Profile I) {i j : ℕ}

def time := P.step * I.card

def spent (j : ℕ) := P.step * ∑ i ∈ I with i < j, P.d i

def balance (j : ℕ) := min 1 (P.spent j)

def rewards (p : ℝ) (h : ℕ) (i : ℕ) :=
  gain p h (P.w i) (P.balance i) (P.d i) (P.e i)

def yieldAt (p : ℝ) (h : ℕ) (i : ℕ) :=
  rent p h (P.w i) (P.balance i)

def actual (h : ℕ) (δ : ℝ) (i : ℕ) :=
  ranked h (P.w i) (P.x i) (P.e i) - P.x i -
    P.e i * max 0 (1-P.balance i-δ)

def exposure (h : ℕ) (i : ℕ) :=
  min (P.x i) (1-ranked h (P.w i) (P.x i) (P.e i))

lemma x0 (hi : i ∈ I) : 0 ≤ P.x i := (P.w0 i hi).trans (P.wx i hi)
lemma x1 (hi : i ∈ I) : P.x i ≤ 1 := by linarith [P.d0 i hi,P.e0 i hi,P.total i hi]
lemma w1 (hi : i ∈ I) : P.w i ≤ 1 := (P.wx i hi).trans (P.x1 hi)
lemma budget (hi : i ∈ I) : P.d i + P.e i ≤ 1-P.w i :=
  (P.total i hi).le.trans (sub_le_sub_left (P.wx i hi) _)

lemma time_nonneg : 0 ≤ P.time := mul_nonneg P.step_pos.le (by positivity)

lemma capped (i : ℕ) : P.balance i ≤ 1 := min_le_left ..

lemma balance_le (hj : j ∈ I) : P.balance j ≤ P.time * (1-P.w j) := by
  apply (min_le_right ..).trans
  have ha : (∑ i ∈ I with i < j, P.d i) ≤ ∑ i ∈ I with i < j, (1-P.w j) := by
    apply sum_le_sum
    intro i hi
    obtain ⟨hi,hij⟩ := mem_filter.mp hi
    linarith [P.order i hi j hj hij,P.budget hi,P.e0 i hi]
  rw [sum_const,nsmul_eq_mul] at ha
  unfold spent time
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ P.step_pos.le
  exact ha.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_filter_le I (· < j))) (sub_nonneg.mpr (P.w1 hj)))

lemma rent_nonneg (p : ℝ) (h : ℕ) (hi : i ∈ I) : 0 ≤ P.yieldAt p h i :=
  mul_nonneg (sub_nonneg.mpr (P.w1 hi)) (le_max_left ..)

lemma row_bound (hp : 0 ≤ p) (h : ℕ) (hi : i ∈ I) :
    P.rewards p h i ≤ P.yieldAt p h i := by
  unfold rewards gain yieldAt rent
  apply add_le_of_nonpos_of_le
  · rw [neg_mul,neg_mul]
    exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (P.d0 i hi) hp) (terms_nonneg h (P.w0 i hi)))
  exact mul_le_mul_of_nonneg_right (by linarith [P.budget hi,P.d0 i hi]) (le_max_left ..)

end Profile

end SecondTransition
end
