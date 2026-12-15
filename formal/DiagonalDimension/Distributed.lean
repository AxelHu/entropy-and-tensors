import DiagonalDimension.Net

/-! The reverse Hausdorff bound by distributing a small-ball estimate over countable covers. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

open Metric MeasureTheory Filter Topology
open scoped ENNReal NNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable (ν : Measure X) [IsProbabilityMeasure ν] (S : Set X)

omit [BorelSpace X] in
lemma distributed {δ d : ℝ} (hδ : 0 < δ) (hd : 0 ≤ d)
    (h : ∀ r, 0 < r → r < δ → ∀ x ∈ S, ν.real (ball x r) ≤ r^d)
    (T : Set X) (hT : ediam T ≤ ENNReal.ofReal (δ/2)) :
    ν (S ∩ T) ≤ ediam T ^ d := by
  rcases (S ∩ T).eq_empty_or_nonempty with e|⟨x,hx⟩
  · simp [e]
  let b := (ediam T).toReal
  have hp : 0 ≤ b := ENNReal.toReal_nonneg
  have h₁ : b < δ := by
    have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hT
    rw [ENNReal.toReal_ofReal (by positivity)] at ht
    exact ht.trans_lt (by linarith)
  have hf := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hT
  have h₂ : ν.real (S ∩ T) ≤ b ^ d := by
    have he : Tendsto id (𝓝[>] b) (𝓝 b) := tendsto_id.mono_right nhdsWithin_le_nhds
    refine ge_of_tendsto (he.rpow_const (.inr hd)) ?_
    have hb : ∀ᶠ r in 𝓝[>] b, b < r := self_mem_nhdsWithin
    filter_upwards [hb, he.eventually_lt_const h₁] with r hr hu
    refine le_trans (measureReal_mono ?_) (h r (hp.trans_lt hr) hu x hx.1)
    intro y hy
    apply mem_ball.mpr
    refine lt_of_le_of_lt ((ENNReal.ofReal_le_iff_le_toReal hf).mp ?_) hr
    rw [←edist_dist]
    exact ediam_le_iff.mp le_rfl y hy.2 x hx.2
  have h₃ := ENNReal.ofReal_le_ofReal h₂
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _),
    ←ENNReal.ofReal_rpow_of_nonneg hp hd,show ENNReal.ofReal b = ediam T from
      ENNReal.ofReal_toReal hf] at h₃
  exact h₃

lemma light_dimension {d : ℝ≥0} (hs : ν S ≠ 0)
    (h : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x ∈ S, ν.real (ball x r) ≤ r^(d:ℝ)) :
    (d:ℝ≥0∞) ≤ dimH S := by
  obtain ⟨δ,hδ,h⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).mp h
  apply le_dimH_of_hausdorffMeasure_ne_zero
  refine ne_of_gt ((pos_iff_ne_zero.mpr hs).trans_le ?_)
  rw [Measure.hausdorffMeasure_apply]
  refine le_iSup_of_le (ENNReal.ofReal (δ/2))
    (le_iSup_of_le (ENNReal.ofReal_pos.mpr (half_pos hδ)) ?_)
  refine le_iInf fun t => le_iInf fun ht => le_iInf fun hδt => ?_
  have hu : S ⊆ ⋃ n, S ∩ t n := by
    intro x hx
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp (ht hx)
    exact Set.mem_iUnion.mpr ⟨n,hx,hn⟩
  refine (measure_mono hu).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun n => ?_))
  rcases (t n).eq_empty_or_nonempty with he|he
  · simp [he]
  exact le_iSup_of_le he
    (distributed ν S hδ d.2 (fun _ hr hu => h ⟨hr,hu⟩) (t n) (hδt n))

end DiagonalDimension
