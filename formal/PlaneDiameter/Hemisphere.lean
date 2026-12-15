import PlaneDiameter.Gap

/-! Contacts of a least disk cannot all lie in an open semicircle. -/
noncomputable section
open Finset Set Complex
open scoped Real
namespace PlaneDiameter
set_option maxHeartbeats 1800000
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

lemma no_open_half {x : ι → ℂ} {c : ℂ} {r : ℝ} (hc : LeastDisk x c r) (hr : 0<r)
    (a : ℝ) (h : ∀ i, dist c (x i) = r → ∃ u, c - x i = spoke u r ∧ 0 < Real.cos (u-a)) :
    False := by
  have part (i : ι) : ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 < t → t ≤ ε →
      dist (c-spoke a t) (x i) < r := by
    rcases (hc.mem i).eq_or_lt with hi|hi
    · obtain ⟨u,he,hu⟩ := h i hi
      refine ⟨r*Real.cos (u-a),by positivity,fun t ht ht' => ?_⟩
      rw [dist_eq_norm,sub_right_comm,he]
      apply lt_of_pow_lt_pow_left₀ 2 hr.le
      rw [spoke_law]
      linarith [mul_le_mul_of_nonneg_left ht' ht.le,sq_pos_of_pos ht]
    · refine ⟨(r-dist c (x i))/2,by linarith,fun t ht ht' => ?_⟩
      rw [dist_eq_norm,sub_right_comm]
      refine lt_of_le_of_lt (norm_sub_le _ _) ?_
      rw [spoke_norm a ht.le,←dist_eq_norm]
      linarith
  choose ε hε hlim using part
  obtain ⟨i,hi⟩ := hc.opt c
  letI : Nonempty ι := ⟨i⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ ε Finset.univ_nonempty
  obtain ⟨k,hk⟩ := hc.opt (c - spoke a (ε j))
  exact hk.not_gt (hlim k (ε j) (hε j) (hj k (Finset.mem_univ _)))

lemma width_half {x : ι → ℂ} {c : ℂ} {r : ℝ} (hc : LeastDisk x c r) (hr : 0<r)
    {l h g : ℝ} (he : ∀ i, dist c (x i) = r →
      ∃ u, c-x i = spoke (g+u) r ∧ u ∈ Set.Icc l h) :
    π ≤ h-l := by
  by_contra! hlt
  apply no_open_half hc hr (g+(l+h)/2)
  intro i hi
  obtain ⟨u,hu,⟨ha,hb⟩⟩ := he i hi
  refine ⟨g+u,hu,Real.cos_pos_of_mem_Ioo ?_⟩
  constructor <;> linarith
