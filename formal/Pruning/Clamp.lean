import Pruning.Rounding

/-! A minimum inclusion probability, plus a budget for mass-sensitive sampling. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

open scoped Classical
variable {I : Type} [Fintype I]

structure LocalCap (K : ℕ) (G m : ℝ) (p g : I → ℝ) : Prop where
  nn : ∀ i, 0 ≤ g i
  sup : #(univ.filter fun i => p i ≠ 0 ∧ g i ≠ 0) ≤ K
  gain : ∀ i, g i ≤ G
  light : ∀ i, p i ≤ m → g i * p i ≤ m
  heavy : ∀ i, m < p i → g i ≤ 1

theorem clamp (K : ℕ) {G m : ℝ} (hg : 1 ≤ G) (hm : 0 < m)
    (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hk : (#(alive p) : ℝ) ≤ K * G)
    (ht : ∑ i, p i ≤ K * m) :
    ∃ w : I → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) ∧
      (∑ i, w i ≤ ((2*K : ℕ) : ℝ)) ∧
      ∀ i, p i ≠ 0 → G⁻¹ ≤ w i ∧ min 1 (p i / m) ≤ w i := by
  have hg' : 0 < G := lt_of_lt_of_le zero_lt_one hg
  let w (i : I) := if p i = 0 then (0:ℝ) else max G⁻¹ (min 1 (p i / m))
  refine ⟨w,?_,?_,fun i hi => ?_⟩
  · intro i
    by_cases z : p i = 0
    · simp [w,z]
    simp only [w,z,if_false]
    exact ⟨(inv_nonneg.mpr hg'.le).trans (le_max_left _ _),
      max_le (inv_le_one_of_one_le₀ hg) (min_le_left _ _)⟩
  · calc
      _ = ∑ i ∈ alive p, w i := by
        symm
        unfold alive
        refine sum_filter_of_ne ?_
        intro i _ hw
        exact lt_of_le_of_ne (hp i) (fun z => hw (by simp [w,←z]))
      _ ≤ ∑ i ∈ alive p, (G⁻¹ + p i / m) := by
        refine sum_le_sum fun i hi => ?_
        have z := (mem_filter.mp hi).2.ne'
        simp only [w,z,if_false]
        exact max_le (le_add_of_nonneg_right (div_nonneg (hp i) hm.le))
          ((min_le_right _ _).trans (le_add_of_nonneg_left (inv_nonneg.mpr hg'.le)))
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul,←sum_div]
        have h1 := (div_le_iff₀ hg').mpr hk
        have h2 := (div_le_iff₀ hm).mpr ((sum_le_univ_sum_of_nonneg (s:=alive p) hp).trans ht)
        rw [←div_eq_mul_inv]
        push_cast
        linarith
  · simp only [w,hi,if_false]
    exact ⟨le_max_left _ _,le_max_right _ _⟩

end Pruning
