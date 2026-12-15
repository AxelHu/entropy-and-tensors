import FixedSlices.OuterMass

/-! Outer preimage masses vanish on every set of strictly smaller dimension. -/
noncomputable section
namespace FixedSlices
open Filter Topology Finset Metric MeasureTheory
open scoped Classical
open DiagonalDimension SimilarityDimension

universe u
variable {Ω Z : Type*} [MeasurableSpace Ω] [MetricSpace Z]
  (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → Z) {d : ℝ}


lemma positive_lower [Nonempty Z] {X : Set Z} (hi : μ (f ⁻¹' X) ≠ 0)
    (h : ∀ b : ℝ, 0 < b → b < d → ∃ C : ℝ, 0 < C ∧
      ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ z, μ.real (f ⁻¹' ball z r) ≤ C*r^b) :
    ENNReal.ofReal d ≤ dimH X := by
  by_contra! hh
  obtain ⟨b,_,hb,he⟩ := ENNReal.lt_iff_exists_real_btwn.mp hh
  have hb' : 0 < b := ENNReal.ofReal_pos.mp (bot_lt_iff_ne_bot.mpr
    (ne_of_gt ((bot_le : (0:ENNReal) ≤ dimH X).trans_lt hb)))
  obtain ⟨C,hC,hc⟩ := h b hb' ((ENNReal.ofReal_lt_ofReal_iff
    (ENNReal.ofReal_pos.mp (bot_le.trans_lt hh))).mp he)
  obtain ⟨R,hR,hg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hc
  letI : MeasurableSpace Z := borel Z
  letI : BorelSpace Z := ⟨rfl⟩
  let M := μ.real (f ⁻¹' X)
  have hM : 0 < M := ENNReal.toReal_pos hi (measure_ne_top _ _)
  let ε := ENNReal.ofReal (M/(2*C))
  have hε : 0 < ε := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨z,r,ht,hr,hm⟩ := cheap_balls hb' (half_pos hR) hb hε
  have hf : f ⁻¹' X ⊆ ⋃ n, f ⁻¹' ball (z n) (r n) := by
    intro x hx
    obtain ⟨i,he⟩ := Set.mem_iUnion.mp (ht hx)
    exact Set.mem_iUnion.mpr ⟨i,he⟩
  have hg' : μ (f ⁻¹' X) ≤ ENNReal.ofReal C * ε := by
    refine (measure_mono hf).trans ((measure_iUnion_le _).trans ?_)
    refine le_trans ?_ (mul_le_mul_right hm (ENNReal.ofReal C))
    rw [←ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i => ?_
    have h₀ := (hr i).1
    have h₁ := hg (show r i ∈ Set.Ioo 0 R from
      ⟨h₀,(hr i).2.trans_lt (half_lt_self hR)⟩) (z i)
    have hx := ENNReal.ofReal_le_ofReal h₁
    rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_mul hC.le,←ENNReal.ofReal_rpow_of_nonneg h₀.le hb'.le] at hx
  rw [show ε = ENNReal.ofReal (M/(2*C)) from rfl,
    ←ENNReal.ofReal_mul hC.le,show C*(M/(2*C)) = M/2 by field_simp] at hg'
  have hs := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg'
  rw [ENNReal.toReal_ofReal (by positivity)] at hs
  exact (half_lt_self hM).not_ge hs

lemma lower_positive [Nonempty Z] {X : Set Z} (hi : μ (f ⁻¹' X) ≠ 0)
    (h : ∀ b : ℝ, 0 < b → b < d → Thin μ f b) : ENNReal.ofReal d ≤ dimH X := by
  apply positive_lower μ f hi
  intro b hb hd
  refine ⟨(2:ℝ)^b,by positivity,?_⟩
  obtain ⟨R,hR,hr⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h b hb hd)
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < R/2 from half_pos hR)] with r h' z
  have ht : 2*r ∈ Set.Ioo 0 R := by constructor <;> linarith [h'.1,h'.2]
  rw [←Real.mul_rpow (by norm_num) h'.1.le]
  exact hr ht _ (fun x hx y hy => by
    linarith [dist_triangle_right (f x) (f y) z,
      mem_ball.mp (show f x ∈ ball z r from hx),mem_ball.mp (show f y ∈ ball z r from hy)])

end FixedSlices
