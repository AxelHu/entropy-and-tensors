import DiagonalDimension.Mass
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Measure.Real

/-! Summable residual costs on a dense sequence of logarithmic depths. -/
noncomputable section
namespace DiagonalDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law
open DiagonalOverlap

open Metric MeasureTheory Filter Topology

lemma over_squares {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    (E : ℕ → Set X) (C K δ : ℝ) (hk : 0 ≤ K) (hδ : δ < 0)
    (h : ∀ n : ℕ, 0 < n → ν.real (E n) ≤ C/n + K * Real.exp (n * δ)) :
    ∀ᵐ x ∂ν, ∀ᶠ n : ℕ in atTop, x ∉ E (n^2) := by
  have hp := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left C
  have hg := (summable_geometric_of_lt_one (Real.exp_pos δ).le
    (Real.exp_lt_one_iff.mpr hδ)).mul_left K
  have hs : Summable (fun n : ℕ => ν.real (E (n^2))) := by
    refine Summable.of_norm_bounded_eventually_nat (hp.add hg) ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
    refine (h (n^2) (by positivity)).trans ?_
    simp only [Nat.cast_pow,←Real.exp_nat_mul,mul_one_div]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ hk
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_right (by exact_mod_cast (show n ≤ n^2 by nlinarith)) hδ.le
  refine ae_eventually_notMem (s:=fun n : ℕ => E (n^2)) ?_
  simpa only [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top ν _)] using hs.tsum_ofReal_ne_top

end DiagonalDimension
