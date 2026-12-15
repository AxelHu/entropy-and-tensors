import PlaneDiameter.Coordinates

/-! Convexity of the mean distance as a function of the point positions. -/
noncomputable section
open Finset Set
namespace PlaneDiameter
set_option maxHeartbeats 1200000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

lemma pair_convex {p : ι → ℝ} (hp : Law p) {M : ℝ} {x y z : ι → E}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (h : ∀ i, z i=a • x i+b • y i)
    (hx : pair p (dm x) ≤ M) (hy : pair p (dm y) ≤ M) :
    pair p (dm z) ≤ M := by
  calc
    _ ≤ a*pair p (dm x)+b*pair p (dm y) := by
      simp only [pair,dm,mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      rw [mul_left_comm a,mul_left_comm b,← mul_add]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hp.pos _) (hp.pos _))
      simp only [dist_eq_norm,h]
      rw [show a • x i + b • y i - (a • x j + b • y j) =
        a • (x i-x j) + b • (y i-y j) by module]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb]
    _ ≤ a*M+b*M := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = M := by rw [← add_mul,hab,one_mul]

lemma hull_finite {X : Set E} {M : ℝ} (hX : Limit X M)
    {p : ι → ℝ} (hp : Law p) (s : Finset ι) (x : ι → E)
    (hx : ∀ i ∈ s, x i ∈ convexHull ℝ X) (hy : ∀ i ∉ s, x i ∈ X) :
    pair p (dm x) ≤ M := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => exact hX _ hp _ (fun i => hy _ (by simp))
  | @insert i s hi ih =>
    let P : Set E := {z | pair p (dm (Function.update x i z)) ≤ M}
    have h : X ⊆ P := by
      intro z hz
      apply ih (Function.update x i z)
      · intro j hj
        have hji : j ≠ i := by intro e; subst j; exact hi hj
        rw [Function.update_of_ne hji]
        exact hx _ (mem_insert_of_mem hj)
      · intro j hj
        by_cases he : j=i
        · subst j
          simpa using hz
        rw [Function.update_of_ne he]
        exact hy j (by simp [he,hj])
    have hc : Convex ℝ P := by
      intro u hu v hv a b ha hb hab
      apply pair_convex hp ha hb hab _ hu hv
      intro j
      by_cases he : j=i
      · subst j
        simp
      simp only [Function.update_of_ne he,← add_smul,hab,one_smul]
    have hh := convexHull_min h hc (hx i (mem_insert_self _ _))
    simpa [P] using hh

theorem hull {X : Set E} {M : ℝ} (hX : Limit X M) : Limit (convexHull ℝ X) M := by
  intro J _ p hp x hx
  exact hull_finite hX hp Finset.univ x (fun i _ => hx i) (by simp)
