import PlaneDiameter.Mix

/-! The exact integer tests used by the finite comparisons, in units T and Q. -/
noncomputable section
open Finset Set
namespace PlaneDiameter
set_option maxHeartbeats 1200000
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
variable {ι κ : Type} [Fintype ι] [Fintype κ]

def T : ℤ := 10^14
def Q : ℤ := 10^12
def budget : ℝ := 6675276/10000000
def error : ℝ := 1/100000000000
def digit (z : κ → ℤ) := fun i => (z i : ℝ) / (Q:ℝ)
def mat (D : κ → κ → ℤ) := fun i j => (D i j : ℝ) / (T:ℝ)
def gross (D : κ → κ → ℤ) (z : κ → ℤ) := fun i => ∑ j, z j * D i j
def fee (D : κ → κ → ℤ) (z : κ → ℤ) := ∑ i, z i * gross D z i

lemma total_digits {z : κ → ℤ} (hz : ∑ i, z i = Q) : ∑ i, digit z i = 1 := by
  simp only [digit, ← sum_div, ← Int.cast_sum, hz]
  norm_num [Q]

lemma size_digits {z : κ → ℤ} (hz : ∑ i, |z i| ≤ 2 * Q) :
    ∑ i, |digit z i| ≤ 2 := by
  have hQ : (0:ℝ) < Q := by norm_num [Q]
  simp only [digit, abs_div, abs_of_pos hQ,← Int.cast_abs,← sum_div, ← Int.cast_sum]
  rw [div_le_iff₀ hQ]
  exact_mod_cast hz

lemma eval_row (D : κ → κ → ℤ) (z : κ → ℤ) (i : κ) :
    row (digit z) (mat D) i = (gross D z i:ℝ) / (T * Q) := by
  simp only [gross, row, digit, mat, Int.cast_sum, Int.cast_mul, sum_div]
  apply sum_congr rfl
  intro j _
  ring

lemma eval_pair (D : κ → κ → ℤ) (z : κ → ℤ) :
    pair (digit z) (mat D) = (fee D z:ℝ) / (T * Q^2) := by
  rw [as_rows,avg]
  simp only [eval_row, fee, digit, Int.cast_sum, Int.cast_mul,sum_div]
  apply sum_congr rfl
  intro i _
  ring

structure UpperTest (X : Set E) (M : ℝ) : Prop where
  test : ∃ (κ : Type) (_ : Fintype κ) (z : κ → ℤ) (D : κ → κ → ℤ) (y : κ → E),
    X = Set.range y ∧ (∑ i, z i) = Q ∧ (∑ i, |z i|) ≤ 2 * Q ∧
    (∀ i j, |dm y i j - mat D i j| ≤ 7/(T:ℝ)) ∧
    (∀ i, ((2 * Q * gross D z i - fee D z : ℤ) : ℝ) / (T * Q^2) + error ≤ M)

def LowerTest (X : Set E) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (z : κ → ℤ) (D : κ → κ → ℤ) (y : κ → E),
    (∀ i, y i ∈ X) ∧ (∑ i, z i) = Q ∧ (∀ i, 0 ≤ z i) ∧
    (∀ i j, |dm y i j - mat D i j| ≤ 7/(T:ℝ)) ∧
    budget ≤ (fee D z:ℝ) / (T * Q^2) - error
