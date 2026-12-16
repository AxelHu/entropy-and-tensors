import SlopeClouds.Anchor

noncomputable section
namespace SlopeClouds
open Finset Metric Filter Topology
open scoped Classical NNReal ENNReal

variable {v θ δ ε : ℝ} {Y : Set ℝ}

lemma spectrum_far (hv : 4 ≤ v) (hθ : θ ∈ Set.Ioo (0:ℝ) 1) :
    spectrum (imageAt v) θ = 1/2 := by
  apply le_antisymm (price_far hv _)
  apply le_price
  rintro e ⟨_,C,ρ,_,hρ,hρ',hc⟩
  by_contra! h
  obtain ⟨n,hn⟩ := q_small hρ
  obtain ⟨p,hg,hp⟩ := (((scale_diverges hθ (sub_pos.mpr h)).eventually
    (eventually_gt_atTop (1024*C))).and (eventually_ge_atTop n)).exists
  have hq := q_pos (6*p)
  have hu := Real.rpow_pos_of_pos hq (1/θ)
  have hR : q (6*p) < ρ := (q_anti (show n ≤ 6*p by omega)).trans_lt hn
  have hh := hc _ (anchor_mem v C_zero) _ _ hu (fine_le hθ hq (q_le_one _)) rfl hR
  have hZ : 0 < scales θ (q (6*p)) := div_pos hq hu
  rw [Real.rpow_sub hZ] at hg
  have hl := (lt_div_iff₀ (Real.rpow_pos_of_pos hZ e)).mp hg
  have hf := anchor_lower hv hu (fine_le hθ hq (q_le_one _)) (q_le_one _)
  unfold scales at hl
  linarith

lemma gap_upper (Y : Set ℝ) (δ : ℝ) : gap Y δ ≤ 1 := price_le (one_allowed _ _)

lemma lower_quasi (Y : Set ℝ) (hδ : 0 < δ) : gap Y δ ≤ quasi Y := by
  apply le_csSup _ (show gap Y δ ∈ {s | ∃ δ : ℝ, 0 < δ ∧ gap Y δ = s}
    from ⟨δ,hδ,rfl⟩)
  exact ⟨1,by rintro _ ⟨t,_,rfl⟩; exact gap_upper _ _⟩

lemma upper_quasi {s : ℝ} (hs : ∀ δ : ℝ, 0 < δ → gap Y δ ≤ s) :
    quasi Y ≤ s := by
  apply csSup_le (s:={s | ∃ δ : ℝ, 0 < δ ∧ gap Y δ = s}) ⟨gap Y 1,1,one_pos,rfl⟩
  rintro _ ⟨a,ha,rfl⟩
  exact hs a ha

lemma spectrum_le_quasi (Y : Set ℝ) (hθ : θ ∈ Set.Ioo (0:ℝ) 1) :
    spectrum Y θ ≤ quasi Y := by
  refine le_trans ?_ (lower_quasi Y (show 0 < 1/θ-1 from
    sub_pos.mpr ((one_lt_div hθ.1).mpr hθ.2)))
  apply price_mono
  intro R r _ _ _ hr
  rw [hr,add_sub_cancel]

lemma gap_antitone (Y : Set ℝ) : Antitone (gap Y) := by
  intro i j h
  apply price_mono
  intro R r hr he hR h'
  exact h'.trans (Real.rpow_le_rpow_of_exponent_ge (hr.trans_le he) hR.le
    (add_le_add le_rfl h))

lemma quasi_limit (Y : Set ℝ) :
    Tendsto (gap Y) (𝓝[>] 0) (𝓝 (quasi Y)) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have he : ∃ δ : ℝ, 0 < δ ∧ a < gap Y δ := by
      by_contra! h
      exact ha.not_ge (upper_quasi h)
    obtain ⟨t,ht,h⟩ := he
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with δ hδ
    exact h.trans_le (gap_antitone Y (show δ < t from hδ).le)
  · intro a ha
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact (lower_quasi Y hδ).trans_lt ha

lemma quasi_good (hv : v ∈ Set.Ioo (0:ℝ) 1) : quasi (imageAt v) = 1 := by
  have h : (6:ℝ)/7 ∈ Set.Ioo (0:ℝ) 1 := by norm_num
  exact le_antisymm (upper_quasi (fun δ _ => gap_upper _ δ))
    ((spectrum_full hv h le_rfl).ge.trans (spectrum_le_quasi _ h))

lemma quasi_far (hv : 4 ≤ v) : quasi (imageAt v) = 1/2 := by
  have h : (6:ℝ)/7 ∈ Set.Ioo (0:ℝ) 1 := by norm_num
  exact le_antisymm (upper_quasi (fun _ _ => price_far hv _))
    ((spectrum_far hv h).ge.trans (spectrum_le_quasi _ h))

end SlopeClouds
