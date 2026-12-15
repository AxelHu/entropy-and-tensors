import SimilaritySlices.Natural
import SimilaritySlices.Attractor
import SimilarityDimension.Dimensions

/-! The classical cylinder cover bound, including similarity exponent zero. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

open Metric MeasureTheory Filter Topology Real
variable {X : Set E} {s : ℝ}

omit [FiniteDimensional ℝ E] in
lemma cylinder_diam (hc : IsCompact X) (w : W A n) :
    ediam (D.F w '' X) ≤ ENNReal.ofReal (D.L w * diam X) := by
  refine ediam_le_of_forall_dist_le ?_
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  rw [dist_eq_norm,D.F_dist,←dist_eq_norm]
  exact mul_le_mul_of_nonneg_left (dist_le_diam_of_mem hc.isBounded hx hy) (D.Lpos _).le

omit [FiniteDimensional ℝ E] in
lemma cylinder_sum (hc : IsCompact X) (hs : 0 ≤ s) (hp : ∀ a, D.μ.p a = D.r a ^ s)
    (n : ℕ) :
    (∑ w : W A n, ediam (D.F w '' X) ^ s) ≤ ENNReal.ofReal (diam X ^ s) := by
  calc
    _ ≤ ∑ w : W A n, ENNReal.ofReal ((D.law n).p w * diam X ^ s) := by
      refine sum_le_sum fun w _ => ?_
      have h := ENNReal.rpow_le_rpow (D.cylinder_diam hc w) hs
      rwa [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (D.Lpos _).le diam_nonneg) hs,
        Real.mul_rpow (D.Lpos _).le diam_nonneg,D.natural_word hp] at h
    _ = _ := by
      rw [←ENNReal.ofReal_sum_of_nonneg (fun w _ => mul_nonneg ((D.law n).nn w)
        (Real.rpow_nonneg diam_nonneg _)),←sum_mul, (D.law n).total, one_mul]

theorem set_upper (hc : IsCompact X) (h : X ⊆ ⋃ a, D.letter a '' X) (hs : 0 ≤ s)
    (hp : ∀ a, D.μ.p a = D.r a ^ s) :
    dimH X ≤ min (ENNReal.ofReal s) (finrank ℝ E) := by
  refine le_min ?_ ((dimH_mono (Set.subset_univ _)).trans_eq (Real.dimH_univ_eq_finrank E))
  have hr : Tendsto (fun n : ℕ => ENNReal.ofReal ((exp (-D.low))^n * diam X)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (D.shrink_zero.mul_const (diam X))
  rw [ENNReal.ofReal_eq_coe_nnreal hs]
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  apply dimH_le_of_hausdorffMeasure_ne_top
  refine ne_top_of_le_ne_top ENNReal.ofReal_ne_top (b:=ENNReal.ofReal (diam X^s)) ?_
  refine (Measure.hausdorffMeasure_le_liminf_sum (ι:=fun n => W A n) s X _ hr
    (fun _ w => D.F w '' X) (Eventually.of_forall fun n w => ?_)
    (Eventually.of_forall (D.cylinder_cover h))).trans ?_
  · exact (D.cylinder_diam hc w).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (D.shrink w) diam_nonneg))
  · exact liminf_le_of_frequently_le (Eventually.of_forall (D.cylinder_sum hc hs hp)).frequently


end SIFS

end SimilarityDimension
