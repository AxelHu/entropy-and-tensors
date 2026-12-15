import GraphMenus.Dilation

/-! The cardinality-only bound and a nonuniform improvement. -/
open Finset
noncomputable section
namespace GraphMenus

def inflation (k : ℕ) : ℝ := √(2-2/(k:ℝ))

theorem one_le_inflation {k : ℕ} (hk : 2 ≤ k) : 1 ≤ inflation k := by
  have h : (2:ℝ) ≤ k := by exact_mod_cast hk
  apply Real.le_sqrt_of_sq_le
  have ht : (2:ℝ)/k ≤ 1 := (div_le_iff₀ (by linarith : (0:ℝ)<k)).mpr (by linarith)
  linarith

theorem sq_inflation {k : ℕ} (hk : 2 ≤ k) : (inflation k)^2 = 2-2/(k:ℝ) := by
  have h : (2:ℝ) ≤ k := by exact_mod_cast hk
  have ht : (2:ℝ)/k ≤ 1 := (div_le_iff₀ (by linarith : (0:ℝ)<k)).mpr (by linarith)
  exact Real.sq_sqrt (by linarith)

variable {ι X : Type*} [Fintype ι] [PseudoMetricSpace X] [Nonempty X]

theorem count_cost (hk : 2 ≤ Fintype.card ι) (a : ι → ℝ) :
    (2-(inflation (Fintype.card ι))^2)*(∑ i, a i)^2 ≤ 2*(∑ i, (a i)^2) := by
  have ht : (2:ℝ) ≤ Fintype.card ι := by exact_mod_cast hk
  rw [sq_inflation hk, sub_sub_cancel, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  have h : (∑ i, a i)^2 ≤ (Fintype.card ι : ℝ) * (∑ i, (a i)^2) := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) a
  linarith

theorem dilation (hX : CN X) (hk : 2 ≤ Fintype.card ι)
    (x : ι → X) (a r : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hr : ∀ i, 0 ≤ r i)
    (cover : ∀ i j, dist (x i) (x j) ≤ r i + r j)
    {P : ℝ} (hp : 0 ≤ P) (test : ∀ z, P ≤ ∑ i, a i * dist z (x i)) :
    P ≤ inflation (Fintype.card ι)*(∑ i, a i * r i) :=
  weighted_bound hX x a r ha hr cover hp test (one_le_inflation hk) (count_cost hk a)

def effective (a : ι → ℝ) : ℝ :=
  max 1 (√(2-2*(∑ i, (a i)^2)/(∑ i, a i)^2))

theorem effective_cost (a : ι → ℝ) :
    (2-effective a^2)*(∑ i, a i)^2 ≤ 2*(∑ i, (a i)^2) := by
  set A := ∑ i, a i
  set B := ∑ i, (a i)^2
  by_cases h : A = 0
  · have hB : 0 ≤ B := sum_nonneg fun i _ => sq_nonneg _
    rw [h]
    linarith
  have h1 : 2-2*B/A^2 ≤ effective a^2 := by
    by_cases hh : 0 ≤ 2-2*B/A^2
    · exact (Real.sq_sqrt hh).symm.le.trans
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _)
    · exact (not_le.mp hh).le.trans (sq_nonneg _)
  rw [← le_div_iff₀ (sq_pos_of_ne_zero h)]
  linarith

end GraphMenus
