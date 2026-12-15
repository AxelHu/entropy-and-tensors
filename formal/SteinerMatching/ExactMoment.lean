import SteinerMatching.Sharp

/-! Equality records in the two moment estimates. -/
noncomputable section
open Finset Module
open scoped RealInnerProductSpace
namespace SteinerMatching
variable {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
set_option maxHeartbeats 1400000

variable [Fintype ι]

omit [InnerProductSpace ℝ E] in
lemma linear_norm {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hR : ∑ i, r i = 1)
    {x : ι → E} {c : ℝ} (hc : 0 < c) (ha : c ≤ ∑ i, ‖x i‖)
    (ht : quad (fun i => (r i)⁻¹) x ≤ c^2) (i : ι) : ‖x i‖ = c*r i := by
  let g (j : ι) := (r j)⁻¹*(‖x j‖-c*r j)^2
  have hq (j) : g j=(r j)⁻¹*‖x j‖^2-2*c*‖x j‖+c^2*r j := by
    unfold g
    have := hr j
    field_simp;ring
  have hn (j) : 0 ≤ g j := mul_nonneg (inv_nonneg.mpr (hr j).le) (sq_nonneg _)
  have hu : ∑ j, g j ≤ 0 := by
    simp only [hq,sum_add_distrib,sum_sub_distrib,← mul_sum,hR]
    unfold quad at ht
    nlinarith only [ht,mul_le_mul_of_nonneg_left ha hc.le]
  have hz := le_antisymm ((single_le_sum (f:=g) (fun j _ => hn j) (mem_univ i)).trans hu) (hn i)
  unfold g at hz
  rw [mul_eq_zero, or_iff_right (ne_of_gt (inv_pos.mpr (hr i))), sq_eq_zero_iff,sub_eq_zero] at hz
  exact hz

lemma single_exact (x y : E) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    r⁻¹*s⁻¹*(low r s (dist x y)*high r s (dist x y)+((‖x‖^2-r^2)-(‖y‖^2-s^2))^2) =
      4*(r*s-gap r x*gap s y + gap r x*(s⁻¹*⟪x,y⟫) + gap s y*(r⁻¹*⟪x,y⟫)
        - r⁻¹*s⁻¹*⟪x,y⟫^2) := by
  unfold low high gap
  rw [dist_eq_norm, norm_sub_sq_real]
  field_simp
  ring

lemma exact_second {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hR : ∑ i, r i = 1)
    {x : ι → E} (hw : ∑ i, (r i)⁻¹ • x i = 0) :
    total (fun i j => (r i)⁻¹*(r j)⁻¹*
      (low (r i) (r j) (dist (x i) (x j))*high (r i) (r j) (dist (x i) (x j))+((‖x i‖^2-(r i)^2)-(‖x j‖^2-(r j)^2))^2)) =
      2*(1-(quad (fun i => (r i)⁻¹) x-1)^2-energy (fun i => (r i)⁻¹) x) := by
  let w := fun i => (r i)⁻¹
  let b := fun i => gap (r i) (x i)
  have he : ∑ i, b i = quad w x-1 := by simp [b,gap,sum_sub_distrib,hR,quad,w]
  simp_rw [fun i j => single_exact (x i) (x j) (hr i) (hr j)]
  rw [total_mul]
  simp only [total,sum_sub_distrib,sum_add_distrib]
  have h₁ := centered_left hw b
  have h₂ := centered_right hw b
  rw [h₁,h₂,← sum_mul_sum,← sum_mul_sum,hR,he]
  unfold energy w
  ring

end SteinerMatching
