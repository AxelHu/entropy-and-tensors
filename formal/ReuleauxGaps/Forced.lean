import ReuleauxGaps.Restart

/-! Oscillation without assuming a value or a rate of decay at the corner. -/

noncomputable section
open Set MeasureTheory
namespace ReuleauxGaps
set_option maxHeartbeats 900000

open Filter Topology
variable {P f : ℝ → ℝ}

lemma forced_integrability (hm : Measurable f)
    (hi : ∀ s ∈ half, Integrable (fun t => B s t*f t) area)
    {b M : ℝ} (hv : 0 < b) (hM : 0 < M)
    (h : ∀ s ∈ strip, s < b → (∫ t, B s t*|f t| ∂area) ≤ M) :
    Integrable (fun t => B 0 t*f t) area := by
  have hns : ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ strip := Ioo_mem_nhdsGT (by norm_num)
  have hnb : ∀ᶠ s in 𝓝[>] (0:ℝ), s < b :=
    (eventually_lt_nhds hv).filter_mono nhdsWithin_le_nhds
  obtain ⟨z,hz,hh⟩ := exists_seq_forall_of_frequently (hns.and hnb).frequently
  let F := fun (s t : ℝ) => B s t*|f t|/M
  have hu : Integrable (F 0) area := by
    refine (fatou_one (f:=fun n => F (z n))
      (fun n => (absolute_cost (hi _ (strip_half (hh n).1))).div_const _) ?_ ?_ ?_ ?_).1
    · exact fun _ => Eventually.of_forall (fun _ => div_nonneg
        (mul_nonneg (B_nonneg _ _) (abs_nonneg _)) hM.le)
    · exact Eventually.of_forall (fun _ => div_nonneg
        (mul_nonneg (B_nonneg _ _) (abs_nonneg _)) hM.le)
    · intro n
      unfold F
      rw [integral_div,div_le_one hM]
      exact h _ (hh n).1 (hh n).2
    · filter_upwards [ae_half] with t ht
      exact (((B_cont_zero ht).tendsto.comp (tendsto_nhds_of_tendsto_nhdsWithin hz)).mul_const
        |f t|).div_const M
  apply integrable_norm_iff ?_ |>.mp
  · apply (hu.mul_const M).congr
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (B_nonneg _ _)]
    exact div_mul_cancel₀ _ hM.ne'
  · have h0 : Measurable (fun t => B 0 t) := by unfold B K D r d;fun_prop
    exact h0.aestronglyMeasurable.mul hm.aestronglyMeasurable

theorem oscillation
    (hm : Measurable f) (hf : Integrable f area) (hc : ContinuousOn f strip)
    (hp : Measurable P) (hb : ∀ s ∈ half, 1/5 ≤ s^2*P s ∧ s^2*P s ≤ 3/5)
    (ha : Narrow (scaled P))
    (hi : ∀ s ∈ half, Integrable (fun t => B s t*f t) area)
    (h1 : ∀ s ∈ half, f s + (∫ t, B s t * f t ∂area) = 1)
    {b : ℝ} (hv : 0 < b) :
    (∃ s ∈ Ioo 0 b, 0 < f s) ∧ ∃ s ∈ Ioo 0 b, f s < 0 := by
  by_contra h
  have hs : ∃ c : ℝ, |c| = 1 ∧ ∀ t ∈ Ioo 0 b, |f t| = c*f t := by
    by_cases e : ∃ s ∈ Ioo 0 b, 0 < f s
    · have en := fun t ht => not_lt.mp (fun hh => h ⟨e,t,ht,hh⟩)
      exact ⟨1, by norm_num, fun t ht => by rw [one_mul,abs_of_nonneg (en t ht)]⟩
    · push Not at e
      exact ⟨-1,by norm_num, fun t ht => by rw [neg_one_mul,abs_of_nonpos (e t ht)]⟩
  obtain ⟨c,hc',hsgn⟩ := hs
  obtain ⟨M,hM,he⟩ := bounded_row hf hb ha hi h1 hv hc' hsgn
  have h0 := forced_integrability hm hi hv hM he
  have hz := endpoint h0 hi h1
  apply h
  apply sign_changes hm hf hc hp hb ha _ _ h1 hv
  · intro s ht
    simpa only [W,sub_mul,Pi.sub_def] using h0.sub (hi s (strip_half ht))
  · intro s ht
    simp only [W,sub_mul]
    rw [integral_sub h0 (hi s ht),hz]
    linarith [h1 s ht]
