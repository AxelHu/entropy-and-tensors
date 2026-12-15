import RealOverlap.Predictor
import Mathlib.Algebra.Order.Ring.GeomSum

/-! A product of geometric sub-probabilities codes nonnegative multiplicities. -/
noncomputable section
namespace RealOverlap
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law

variable {τ : Type*} [Fintype τ] {N : ℕ}

def wordWeight (m : ℝ) (u : τ → Fin N) :=
  ∏ t, ((m/(m+1)) ^ (u t).val) * (1/(m+1))

lemma wordWeight_pos {m : ℝ} (hm : 0 < m) (u : τ → Fin N) : 0 < wordWeight m u :=
  prod_pos fun _ _ => by positivity

lemma wordWeight_sum [DecidableEq τ] {m : ℝ} (hm : 0 < m) :
    ∑ u : τ → Fin N, wordWeight m u ≤ 1 := by
  let a := m/(m+1)
  have he : 1/(m+1) = 1-a := by
    unfold a
    have : 0 < m+1 := by positivity
    field_simp
    ring
  have hs : (∑ i : Fin N, a ^ i.val * (1/(m+1))) ≤ 1 := by
    rw [← sum_mul, Fin.sum_univ_eq_sum_range (fun i => a ^ i), he, geom_sum_mul_neg]
    exact sub_le_self 1 (pow_nonneg (by unfold a; positivity) _)
  have h := Fintype.prod_sum (κ := fun _ : τ => Fin N)
    (fun _ i => a ^ i.val * (1/(m+1)))
  unfold wordWeight
  rw [← h]
  exact prod_le_one (fun _ _ => sum_nonneg (fun i _ => by unfold a; positivity))
    (fun _ _ => hs)

lemma wordWeight_cost {m : ℝ} (hm : 0 < m) (u : τ → Fin N) :
    -Real.log (wordWeight m u) ≤
       (Fintype.card τ : ℝ) * Real.log (m+1) + (∑ t, ((u t).val : ℝ))/m := by
  have h : -Real.log (m/(m+1)) ≤ 1/m := by
    rw [← Real.log_inv, inv_div]
    refine le_trans (Real.log_le_sub_one_of_pos (by positivity)) ?_
    exact le_of_eq (by field_simp; ring)
  rw [wordWeight, Real.log_prod (fun _ _ => by positivity), ← sum_neg_distrib]
  calc
    _ ≤ ∑ t, (Real.log (m+1) + ((u t).val : ℝ)/m) := by
      refine sum_le_sum fun t _ => ?_
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, one_div,
        Real.log_inv, div_eq_mul_inv _ m]
      simp only [div_eq_mul_inv] at h ⊢
      simp only [one_mul] at h
      linarith [mul_le_mul_of_nonneg_left h
        (show 0 ≤ ((u t).val : ℝ) by positivity)]
    _ = _ := by rw [sum_add_distrib, sum_const, nsmul_eq_mul, card_univ]; simp only [div_eq_mul_inv, sum_mul]

end RealOverlap
