import SimilarityDimension.CenteredCost
import DiagonalDimension.Spread

/-! Interchange of finite expectations with Haar energy and the exact paired-variance identity. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module Filter Topology Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {K : Subgroup (Spin E)} {X Y : Op E} {t : ℝ}

variable {H : Subgroup (Spin E)} {r : ℝ}

open MeasureTheory Real
variable {u v : Spin E} {f g : Spin E → ℝ} {B δ L : ℝ}

variable {J : Type*} [Fintype J]


lemma absorb_mean (μ : Law J) (v : J → ℝ) (hb : ∀ j, |v j| ≤ B) : |mean μ v| ≤ B := by
  rw [abs_le]
  exact ⟨(mean_const μ (-B)).ge.trans (mean_mono μ fun j => (abs_le.mp (hb j)).1),
    (mean_mono μ fun j => (abs_le.mp (hb j)).2).trans (mean_const μ _).le⟩

lemma mean_at (μ : Law J) (v : J → ℝ) (hb : ∀ j, 0 ≤ v j) (j : J) :
    μ.p j * v j ≤ mean μ v :=
  single_le_sum (f:=fun x => μ.p x*v x) (fun i _ => mul_nonneg (μ.nn i) (hb i)) (mem_univ j)

lemma haar_mean {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
    (μ : Law J) (v : J → G → ℝ) (hc : ∀ j, Continuous (v j)) :
    (∫ x, mean μ (fun j => v j x) ∂uniformHaar G) =
      mean μ (fun j => ∫ x, v j x ∂uniformHaar G) := by
  unfold mean
  rw [integral_finset_sum _ (fun j _ => (haar_integrable (hc j)).const_mul _)]
  simp_rw [integral_const_mul]

lemma mean_cont {G : Type*} [TopologicalSpace G] (μ : Law J)
    (v : J → G → ℝ) (hc : ∀ j, Continuous (v j)) :
    Continuous (fun x => mean μ (fun j => v j x)) := by
  unfold mean
  exact continuous_finset_sum _ (fun i _ => continuous_const.mul (hc i))

lemma energy_variance (μ : Law J) (v : J → Spin E → ℝ) (hc : ∀ j, Continuous (v j)) :
    mean (indep μ μ) (fun p => energy (v p.1-v p.2)) =
      2*(mean μ (fun j => energy (v j))-energy (fun x => mean μ (fun j => v j x))) := by
  unfold energy
  rw [←haar_mean (indep μ μ) (fun p x => ((v p.1-v p.2) x)^2)
        (fun p => ((hc p.1).sub (hc p.2)).pow 2),
      ←haar_mean μ (fun j x => (v j x)^2) (fun j => (hc j).pow 2),
      ←integral_sub (haar_integrable (mean_cont _ _ (fun j => (hc j).pow 2)))
        (haar_integrable ((mean_cont _ _ hc).pow 2)),←integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => spread_eq μ (fun j => v j x))

end SimilarityDimension
