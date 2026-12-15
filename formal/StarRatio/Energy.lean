import StarRatio.Even
import StarRatio.Compare

/-! Reassemble the radial and angular estimates at arbitrary positive radii. -/
open MeasureTheory Metric Module Filter Topology Finset
open scoped RealInnerProductSpace
noncomputable section
namespace StarRatio
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
set_option maxHeartbeats 950000
variable {ι : Type*} [Fintype ι]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
lemma cosine (x y : Shell E) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (r⁻¹+s⁻¹)/2 * ‖r • (x:E)-s • (y:E)‖ =
      weight r s * (1-saving (q r s*⟪(x:E),(y:E)⟫)) := by
  rw [weight,saving,sub_sub_cancel,mul_assoc,← Real.sqrt_mul (by positivity)]
  have h : (r^2+s^2)*(1-q r s*⟪(x:E),(y:E)⟫)=‖r • (x:E)-s • (y:E)‖^2 := by
    rw [norm_sub_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
      Real.norm_of_nonneg hr.le,Real.norm_of_nonneg hs.le,norm_shell,norm_shell]
    unfold q
    field_simp
    ring
  rw [h,Real.sqrt_sq (norm_nonneg _)]

omit [Fintype ι] in
lemma pair_bound (hd : 3 ≤ finrank ℝ E) (x : ι → Shell E) {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) (i j) :
    (r i)⁻¹ * ‖r i • (x i:E)-r j • (x j:E)‖ +
    (r j)⁻¹ * ‖r j • (x j:E)-r i • (x i:E)‖ + 2*angular saving x r i j ≤
      chord E*((r i)⁻¹ * r j+(r j)⁻¹ * r i) := by
  have hi := hr i
  have hj := hr j
  obtain ⟨hp,hb⟩ := q_range hi hj
  have h' : weight (r i) (r j)*(1-mean E saving (q (r i) (r j))) ≤
      chord E*(q (r i) (r j))⁻¹ := by
    rw [← div_eq_mul_inv,le_div_iff₀ hp,mul_right_comm,weight_amp hi hj]
    exact radial_comparison E hd hp hb
  rw [q_inv hi hj] at h'
  rw [angular,norm_sub_rev (r j • (x j:E))]
  linarith only [h',cosine (x i) (x j) hi hj]

lemma balance {ι : Type*} [Fintype ι] (w : ι → ℝ) (f : ι → ι → ℝ) :
    (∑ i, ∑ j, w i*w j*f j i) = ∑ i, ∑ j, w i*w j*f i j := by
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [mul_comm (w i)]

/-- Pairwise symmetrization with inverse-radius weights; the weights $w_i$
are arbitrary nonnegative masses, not assumed to sum to one. -/
lemma polar (hd : 3 ≤ finrank ℝ E) (x : ι → Shell E) {r w : ι → ℝ}
    (hr : ∀ i, 0 < r i) (hw : ∀ i, 0 ≤ w i) {b : ℝ}
    (hb : b ≤ surplus x r w saving) :
    (∑ i, ∑ j, w i*w j*((r i)⁻¹*‖r i • (x i:E)-r j • (x j:E)‖)) + b ≤
      chord E * ∑ i, ∑ j, w i*w j*((r i)⁻¹*r j) := by
  have h := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) fun j _ =>
    mul_le_mul_of_nonneg_left (pair_bound hd x hr i j) (mul_nonneg (hw i) (hw j)))
  have hD := balance w (fun i j => (r i)⁻¹*‖r i • (x i:E)-r j • (x j:E)‖)
  have hR := balance w (fun i j => (r i)⁻¹*r j)
  unfold surplus at hb
  simp only [mul_add,mul_left_comm (_*_) (chord E),mul_left_comm (_*_) (2:ℝ),
    sum_add_distrib,←mul_sum (a:=chord E),←mul_sum (a:=(2:ℝ))] at h
  rw [hD,hR] at h
  linarith only [hb,h]

end StarRatio
