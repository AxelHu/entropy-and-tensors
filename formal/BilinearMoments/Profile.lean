import BilinearMoments.Debit

noncomputable section
namespace BilinearMoments
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}


namespace Flag
variable {A : Submodule K (V →ₗ[K] X)} (F : Flag A m (m*r))

lemma upper (hm : 0 < m) {i : ℕ} (h : i ∈ range (m*r)) : F.rate i ≤ r := by
  by_cases hi : F.number i = 0
  · simp [rate,hi]
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hm : (0:ℝ)<m)
  exact (F.denominator i hi).2.trans (by exact_mod_cast mem_range.mp h)

lemma debit_pos (hm : 0 < m) (δ : ℝ) (hδ : 0 ≤ δ) :
    0 ≤ debit (m*r) F.number F.rate r δ := by
  unfold debit
  apply sum_nonneg
  intro i hi
  by_cases h : F.number i = 0
  · simp [h]
  have hc := sub_nonneg.mpr (F.upper hm hi)
  apply mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (F.positive _))
  apply add_nonneg (mul_nonneg hδ hc)
  unfold margin
  apply sum_nonneg
  intro j _
  by_cases h' : F.number j = 0
  · simp [h']
  apply mul_nonneg (Nat.cast_nonneg _)
  rcases lt_trichotomy j i with hj|rfl|hj
  · rw [if_pos hj]; exact hc
  · simp
  rw [if_neg hj.not_gt]
  exact sub_nonneg.mpr (F.ordered hm hj h h')

variable [FiniteDimensional K V] [FiniteDimensional K X]

lemma weighted_size :
    (∑ i ∈ range (m*r), (F.number i:ℝ) * F.rate i) = finrank K A := by
  simp_rw [←F.mass]
  rw [←Nat.cast_sum,F.total_size]

/-- The exact deterministic part of the profile debit. -/
theorem profile_charge [Finite K] {B : Submodule K (V →ₗ[K] V →ₗ[K] X)}
    (hm : 0 < m) (h : Compatible A B) (a : ℝ) (ha : 0 ≤ a) :
    (∑ i ∈ range (m*r), (F.size i:ℝ) * room (m*r) F.number F.rate r i) -
      a*(r-1:ℝ)*finrank K A + 2*a*finrank K B ≤
      -debit (m*r) F.number F.rate r (a-finrank K X) +
      2*a*(loss (finrank K X) + (finrank K X:ℝ)/8) := by
  have hb := debit_bound _ _ _ r a _ _ ha (F.defect hm h)
  rw [F.weighted_size,←Nat.cast_sum,F.total_number] at hb
  simp_rw [F.mass]
  exact hb

end Flag


end BilinearMoments
end
