import GraphMenus.Variance

/-! Cauchy--Schwarz and the exact diagonal correction. -/
open Finset
noncomputable section
namespace GraphMenus
variable {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]

theorem weighted_schwarz {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (f g : ι → ℝ) :
    (∑ i, w i * f i * g i)^2 ≤ (∑ i, w i * (f i)^2)*(∑ i, w i * (g i)^2) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => √(w i)*f i) (fun i => √(w i)*g i)
  have h1 : ∀ i, √(w i)*f i*(√(w i)*g i) = w i * f i * g i := fun i => by
    rw [show √(w i)*f i*(√(w i)*g i) = (√(w i))^2*f i*g i by ring, Real.sq_sqrt (hw i)]
  simp only [h1,mul_pow,Real.sq_sqrt (hw _)] at h
  exact h

theorem moment_bound [Nonempty X] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x : ι → X) (r : ι → ℝ) {P : ℝ} (hp : 0 ≤ P)
    (test : ∀ z, P ≤ ∑ i, w i * r i * dist z (x i))
    (hB : 0 < ∑ i, w i * (r i)^2) :
    P^2 ≤ (∑ i, w i * (r i)^2)*(⨅ z, moment w x z) := by
  rw [mul_comm,← div_le_iff₀ hB]
  refine le_ciInf fun z => (div_le_iff₀ hB).mpr ?_
  rw [mul_comm]
  refine le_trans ?_ (weighted_schwarz hw r fun i => dist z (x i))
  exact pow_le_pow_left₀ hp (test z) 2

theorem pair_bound {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x : ι → X) (r : ι → ℝ) (cover : ∀ i j, dist (x i) (x j) ≤ r i + r j) :
    (∑ i, w i * moment w x (x i)) + 4 * (∑ i, (w i*r i)^2) ≤
      2 * (∑ i, w i) * (∑ i, w i * (r i)^2) + 2 * (∑ i, w i*r i)^2 := by
  classical
  set S := ∑ i, w i
  set A := ∑ i, w i*r i
  set B := ∑ i, w i * (r i)^2
  have h : ∀ i, w i * moment w x (x i) + 4*(w i*r i)^2 ≤
      w i*(r i)^2*S+w i*B+2*A*(w i*r i) := by
    intro i
    have h0 : ∀ j, w i * (w j * dist (x i) (x j)^2) +
          (if i = j then 4*(w i*r i)^2 else 0) ≤
          w i*(r i)^2*w j+w i*(w j*(r j)^2)+2*(w j*r j)*(w i*r i) := by
      intro j
      by_cases e : i = j
      · subst j
        simp only [dist_self, if_true]
        exact le_of_eq (by ring)
      · rw [if_neg e]
        have hd := pow_le_pow_left₀ dist_nonneg (cover i j) 2
        nlinarith only [mul_le_mul_of_nonneg_left hd (mul_nonneg (hw i) (hw j))]
    have hh := sum_le_sum (s := univ) (fun j _ => h0 j)
    simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true] at hh
    unfold moment S A B
    simp only [mul_sum, sum_mul]
    exact hh
  have hh := sum_le_sum (s := univ) (fun i _ => h i)
  simp only [sum_add_distrib,← sum_mul, ← mul_sum] at hh
  change _ ≤ B*S+S*B+2*A*A at hh
  linarith
end GraphMenus
