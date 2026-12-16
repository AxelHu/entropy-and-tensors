import TriangleClouds.Replicate

/-! Existence of the actual box dimension, without any separation hypothesis. -/
noncomputable section
namespace TriangleClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

variable {K : Set Space} {t : ℝ}

lemma bounded_cost {ε : ℝ} (he : 0 < ε) (c : ℝ) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r ∧ r < 1 ∧ c ≤ ε * -Real.log r := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (Real.exp_pos (-c / ε))),mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with r hr hr' h₁
  have hp := show 0 < r from hr
  have he' := (lt_div_iff₀ he).mp ((Real.log_lt_iff_lt_exp hp).mpr hr')
  exact ⟨hp,h₁,by linarith⟩

lemma profile_above (h : 0 < t) (h' : t < 1)
    (hf : Fixed (F t) K) (hb : K ⊆ closedBall 0 1) :
    IsBoundedUnder (· ≤ ·) (𝓝[>] 0) (profile K) := by
  refine isBoundedUnder_of_eventually_le (a:=similarityValue t + 1) ?_
  filter_upwards [bounded_cost one_pos (Real.log 3)] with r hr
  obtain ⟨hr,hr',he⟩ := hr
  exact (div_le_iff₀ (neg_pos.mpr (Real.log_neg hr hr'))).mpr (by
    linarith [profile_upper h h' hf hb hr hr'])

lemma one_scale_lower (h : 0 < t) (h' : t < 1) (hf : Fixed (F t) K)
    (hb : K ⊆ closedBall 0 1) {δ : ℝ} (hd : 0 < δ) (hd' : δ < 1) :
    Real.log (N K δ) / -Real.log (t*δ/8) ≤ liminf (profile K) (𝓝[>] 0) := by
  apply le_of_forall_pos_le_add
  intro ε he
  apply sub_le_iff_le_add.mp
  apply le_liminf_of_le (profile_above h h' hf hb).isCoboundedUnder_ge
  filter_upwards [bounded_cost he (Real.log (N K δ))] with r hr
  obtain ⟨hr,hr',hc⟩ := hr
  exact (le_div_iff₀ (neg_pos.mpr (Real.log_neg hr hr'))).mpr
    (by linarith [log_lower h h' hf hb hd hd' hr hr'])

lemma box_limit (h : 0 < t) (h' : t < 1) (hf : Fixed (F t) K)
    (hb : K ⊆ closedBall 0 1) :
    Tendsto (profile K) (𝓝[>] 0) (𝓝 (upperBox K)) := by
  apply tendsto_of_le_liminf_of_limsup_le _ le_rfl (profile_above h h' hf hb) (profile_below K)
  let D := liminf (profile K) (𝓝[>] 0)
  apply le_of_forall_pos_le_add
  intro ε he
  apply limsup_le_of_le (profile_below K).isCoboundedUnder_le
  filter_upwards [bounded_cost he (D * (-Real.log t + Real.log 8))] with r hr
  obtain ⟨hr,hr',hc⟩ := hr
  have hh : t*r/8 < 1 := by nlinarith
  have hl : Real.log (N K r) ≤ D * -Real.log (t*r/8) :=
    (div_le_iff₀ (neg_pos.mpr (Real.log_neg (by positivity) hh))).mp
      (one_scale_lower h h' hf hb hr hr')
  rw [Real.log_div (by positivity) (by norm_num),Real.log_mul h.ne' hr.ne'] at hl
  change profile K r ≤ D + ε
  exact (div_le_iff₀ (neg_pos.mpr (Real.log_neg hr hr'))).mpr (by linarith)

end TriangleClouds
