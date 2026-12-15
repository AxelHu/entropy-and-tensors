import GraphMenus.Simplex

/-! Every bounded-degree graph has small value on the same simplex. -/
open Finset
noncomputable section
namespace GraphMenus

variable {k : ℕ}
def graph_price {X : Type*} [PseudoMetricSpace X] (x : Fin k → X)
    (w : Fin k → Fin k → ℝ) : ℝ := (∑ i, ∑ j, w i j * dist (x i) (x j))/2

theorem simplex_graph (w : Fin k → Fin k → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hdeg : ∀ i, ∑ j, w i j ≤ 1) :
    graph_price vertex w ≤ k * (√2 / 2) := by
  have h : ∀ i, ∑ j, w i j * dist (vertex i) (vertex j) ≤ √2 := by
    intro i
    calc
      _ ≤ ∑ j, w i j * √2 := by
        apply sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (hw i j)
        by_cases e : i = j
        · rw [e, dist_self]; positivity
        exact (simplex_side e).le
      _ ≤ √2 := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left (by positivity) (hdeg i)
  have hh := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  unfold graph_price
  linarith

theorem no_smaller_inflation (hk : 2 ≤ k) {c : ℝ} (hc : 0 ≤ c)
    (hs : c < inflation k) (w : Fin k → Fin k → ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (hdeg : ∀ i, ∑ j, w i j ≤ 1)
    (z : EuclideanSpace ℝ (Fin k)) :
    c * graph_price vertex w < ∑ i, dist z (vertex i) := by
  have h : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (simplex_graph w hw hdeg) hc)
    (lt_of_lt_of_le (mul_lt_mul_of_pos_right hs (by positivity)) (simplex_median hk z))

end GraphMenus
