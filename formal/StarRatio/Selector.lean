import StarRatio.Energy

/-! Inverse-radius sampling, and the location of a good input center. -/
open MeasureTheory Metric Module Filter Topology Finset
open scoped RealInnerProductSpace
noncomputable section
namespace StarRatio
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
set_option maxHeartbeats 950000
variable {ι : Type*} [Fintype ι]

def cost (x : ι → E) (m : ι → ℝ) (y : E) := ∑ j, m j*‖x j-y‖

/-- If the comparison center is not an input, sample with probability
proportional to mass divided by distance to that center. -/
theorem selector_with (hd : 3 ≤ finrank ℝ E) (x : ι → E) (m : ι → ℝ) (y : E)
    (hm : ∀ i, 0 ≤ m i) (hy : ∀ i, x i ≠ y) {b : ℝ}
    (hb : ∀ u : ι → Shell E, b ≤ surplus u (fun i => ‖x i-y‖) m saving) :
    (∑ i, (m i / ‖x i-y‖) * cost x m (x i)) + b ≤
      chord E * ((∑ i, m i / ‖x i-y‖) * cost x m y) := by
  let r := fun i => ‖x i-y‖
  have hr (i) : 0 < r i := norm_pos_iff.mpr (sub_ne_zero.mpr (hy i))
  let u := fun i => (⟨(r i)⁻¹ • (x i-y),by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr (hr i).le)]
    exact inv_mul_cancel₀ (hr i).ne'⟩ : Shell E)
  have hp (i) : r i • (u i:E) = x i-y := smul_inv_smul₀ (hr i).ne' _
  have he (i j) : ‖r i • (u i:E)-r j • (u j:E)‖ = ‖x j-x i‖ := by
    rw [hp,hp,sub_sub_sub_cancel_right,norm_sub_rev]
  have h := polar hd u hr hm (hb u)
  simp only [he] at h
  unfold cost
  simp only [div_eq_mul_inv]
  rw [sum_mul_sum]
  simp only [mul_sum]
  simp only [mul_sum] at h
  convert h using 1
  · congr 1
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    unfold r
    ring
  · apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    unfold r
    ring

/-- The sampling guarantee without any extra term. -/
theorem selector (hd : 3 ≤ finrank ℝ E) (x : ι → E) (m : ι → ℝ) (y : E)
    (hm : ∀ i, 0 ≤ m i) (hy : ∀ i, x i ≠ y) :
    (∑ i, (m i / ‖x i-y‖) * cost x m (x i)) ≤
      chord E * ((∑ i, m i / ‖x i-y‖) * cost x m y) := by
  have h := selector_with hd x m y hm hy (b:=0) (fun u =>
    angular_positive u (fun i => norm_pos_iff.mpr (sub_ne_zero.mpr (hy i))) m)
  rwa [add_zero] at h

/-- The cost at some input point is at most the mean spherical chord
times that at any prescribed center. -/
theorem star_upper [Nonempty ι] (hd : 3 ≤ finrank ℝ E) (x : ι → E)
    (m : ι → ℝ) (y : E) (hm : ∀ i, 0 < m i) :
    ∃ i, cost x m (x i) ≤ chord E * cost x m y := by
  by_cases he : ∃ i, x i=y
  · obtain ⟨i,hi⟩ := he
    refine ⟨i, ?_⟩
    rw [hi]
    exact le_mul_of_one_le_left (sum_nonneg fun j _ =>
      mul_nonneg (hm j).le (norm_nonneg _)) (chord_one E hd)
  push Not at he
  by_contra! hn
  have hs := sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
    mul_lt_mul_of_pos_left (hn i) (div_pos (hm i) (norm_pos_iff.mpr (sub_ne_zero.mpr (he i))))
  rw [← sum_mul,mul_left_comm] at hs
  exact (selector hd x m y (fun i => (hm i).le) he).not_gt hs

theorem unweighted_upper [Nonempty ι] (hd : 3 ≤ finrank ℝ E) (x : ι → E)
    (y : E) : ∃ i, ∑ j, ‖x j-x i‖ ≤ chord E * ∑ j, ‖x j-y‖ := by
  simpa only [cost,one_mul] using star_upper hd x (fun _ => 1) y (fun _ => one_pos)

end StarRatio
