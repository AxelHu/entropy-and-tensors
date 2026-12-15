import BilinearMoments.Polygon

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


/-- Ascending rates; the flag is built from the steep end. -/
def room (N : ℕ) (d : ℕ → ℕ) (y : ℕ → ℝ) (R : ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range N, if j < i then 0 else d j * (R-y j)

def margin (N : ℕ) (d : ℕ → ℕ) (y : ℕ → ℝ) (R : ℝ) (i : ℕ) : ℝ :=
  ∑ j ∈ range N, d j * (if j < i then (R-y i) else y j-y i)

def debit (N : ℕ) (d : ℕ → ℕ) (y : ℕ → ℝ) (R δ : ℝ) : ℝ :=
  ∑ i ∈ range N, d i * y i * (δ * (R-y i) + margin N d y R i)

lemma row_margin (N : ℕ) (d : ℕ → ℕ) (y : ℕ → ℝ) (R : ℝ) (i : ℕ) :
    room N d y R i + margin N d y R i = (∑ j ∈ range N, (d j:ℝ)) * (R-y i) := by
  unfold room margin
  rw [←sum_add_distrib,sum_mul]
  apply sum_congr rfl
  intro j _
  by_cases hj : j < i <;> simp [hj]
  ring

lemma debit_identity (N : ℕ) (d : ℕ → ℕ) (y : ℕ → ℝ) (R a : ℝ) :
    (∑ i ∈ range N, d i * y i * room N d y R i) -
      a*(R-1)*(∑ i ∈ range N, d i * y i) +
      2*a*(∑ i ∈ range N, d i * (y i*(y i-1)/2)) =
      -debit N d y R (a - (∑ i ∈ range N, (d i:ℝ))) := by
  unfold debit
  rw [mul_sum,mul_sum,←sum_sub_distrib,←sum_add_distrib,←sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [show room N d y R i = _ from eq_sub_of_add_eq (row_margin N d y R i)]
  ring

lemma debit_bound (N : ℕ) (d : ℕ → ℕ) (y : ℕ → ℝ) (R a b L : ℝ) (ha : 0 ≤ a)
    (hb : b ≤ (∑ i ∈ range N, (d i:ℝ) * (y i*(y i-1)/2+1/8)) + L) :
    (∑ i ∈ range N, d i * y i * room N d y R i) -
      a*(R-1)*(∑ i ∈ range N, d i * y i) + 2*a*b ≤
      -debit N d y R (a - (∑ i ∈ range N, (d i:ℝ))) +
      2*a*(L + (∑ i ∈ range N, (d i:ℝ))/8) := by
  simp_rw [mul_add] at hb
  rw [sum_add_distrib, ←sum_mul] at hb
  rw [←debit_identity]
  linarith only [mul_le_mul_of_nonneg_left hb ha]


end BilinearMoments
end
