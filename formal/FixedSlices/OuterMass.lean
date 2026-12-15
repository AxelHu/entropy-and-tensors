import FixedSlices.Pace
import SimilaritySlices.CheapBalls

/-! Distribution estimates need only outer preimage masses. -/
noncomputable section
namespace FixedSlices
open Filter Topology Finset Metric MeasureTheory
open scoped Classical
open DiagonalDimension SimilarityDimension

universe u
variable {Ω Z : Type*} [MeasurableSpace Ω] [MetricSpace Z]
  (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → Z) {d : ℝ}


def Thin (a : ℝ) := ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ T : Set Ω,
    (∀ x ∈ T, ∀ y ∈ T, dist (f x) (f y) ≤ r) → μ.real T ≤ r^a

lemma dist_lower [Nonempty Z] {X : Set Z} (hi : ∀ x, f x ∈ X)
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
  let ε := ENNReal.ofReal ((2*C)⁻¹)
  have hε : 0 < ε := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨z,r,ht,hr,hm⟩ := cheap_balls hb' (half_pos hR) hb hε
  have hf : (Set.univ : Set Ω) ⊆ ⋃ n, f ⁻¹' ball (z n) (r n) := by
    intro x _
    obtain ⟨i,he⟩ := Set.mem_iUnion.mp (ht (hi x))
    exact Set.mem_iUnion.mpr ⟨i,he⟩
  have hg' : μ Set.univ ≤ ENNReal.ofReal C * ε := by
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
  rw [measure_univ,show ε = ENNReal.ofReal ((2*C)⁻¹) from rfl,
    ←ENNReal.ofReal_mul hC.le,show C*(2*C)⁻¹ = 1/2 by field_simp] at hg'
  exact (ENNReal.ofReal_lt_one.mpr (by norm_num : (1:ℝ)/2 < 1)).not_ge hg'

lemma thin_lower [Nonempty Z] {X : Set Z} (hi : ∀ x, f x ∈ X)
    (h : ∀ b : ℝ, 0 < b → b < d → Thin μ f b) : ENNReal.ofReal d ≤ dimH X := by
  apply dist_lower μ f hi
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
