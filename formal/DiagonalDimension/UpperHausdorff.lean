import DiagonalDimension.NetExpense

/-! The set of supported points of given local dimension has at most that Hausdorff dimension. -/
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

omit [MetricSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma uniformize (P : ℝ → X → Prop) (h : ∀ x ∈ S, ∀ᶠ r in 𝓝[>] (0:ℝ), P r x) :
    ∃ U : ℕ → Set X, S ⊆ ⋃ n, U n ∧ ∀ n, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x ∈ U n, P r x := by
  refine ⟨fun n => {x | ∀ r : ℝ, 0 < r → r < 1/((n:ℝ)+1) → P r x},fun x hx => ?_,fun n => ?_⟩
  · obtain ⟨a,ha,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h x hx)
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (show 0 < a from ha)
    exact Set.mem_iUnion.mpr ⟨n,fun _ hr hh' => hh ⟨hr,hh'.trans hn⟩⟩
  exact mem_nhdsGT_iff_exists_Ioo_subset.mpr ⟨1/((n:ℝ)+1),show (0:ℝ) < _ by positivity,
    fun r hr x hx => hx r hr.1 hr.2⟩

def regularPoints (d : ℝ) : Set X :=
  {z | z ∈ ν.support ∧ Tendsto (localSlope ν z) (𝓝[>] 0) (𝓝 d)}

lemma regular_upper (d : ℝ) :
    dimH (regularPoints ν d) ≤ ENNReal.ofReal d := by
  by_contra! hh
  obtain ⟨q,hq,ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hh
  have hr : d < (q:ℝ) := by
    rw [←ENNReal.ofReal_coe_nnreal] at hq
    exact lt_of_not_ge fun hn => hq.not_ge (ENNReal.ofReal_le_ofReal hn)
  have h : ∀ z ∈ regularPoints ν d, ∀ᶠ r in 𝓝[>] (0:ℝ),
      r^(q:ℝ) ≤ ν.real (ball z r) := by
    rintro z ⟨hz,hz'⟩
    filter_upwards [small_radii,hz'.eventually_lt_const hr] with r h₀ h₁
    rw [localSlope,div_lt_iff_of_neg (Real.log_neg h₀.1 h₀.2)] at h₁
    rw [←Real.log_le_log_iff (Real.rpow_pos_of_pos h₀.1 _) (real_ball_pos hz h₀.1),
      Real.log_rpow h₀.1]
    exact h₁.le
  obtain ⟨U,hu,hU⟩ := uniformize _ (fun r z => r^(q:ℝ) ≤ ν.real (ball z r)) h
  refine ht.not_ge ((dimH_mono hu).trans ?_)
  rw [dimH_iUnion]
  exact iSup_le fun n => heavy_dimension ν _ (hU n)

end DiagonalDimension
