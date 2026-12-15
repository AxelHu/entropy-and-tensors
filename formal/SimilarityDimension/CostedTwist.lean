import SimilarityDimension.SingleTwist
import SimilarityDimension.NetSum

/-! One small conjugacy difference from four words of a coarse net. -/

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

open scoped commutatorElement
variable {δ C b : ℝ} {u v g h : Spin E} {S : Set (Spin E)}

lemma Net.item (N : Net H S b δ) (hc : IsClosed (H : Set (Spin E)))
    (hδ : δ ≤ 1) (ht : 0 ≤ t) (he : t ≤ δ)
    (hc' : 0 ≤ C) (hr : δ ≤ r/(secondConst C+1))
    (hg : g ∈ H) (hu : ‖depart g‖ ≤ r)
    (hx : Jet H X) (hy : ‖X‖ ≤ C) :
    ∃ w ∈ H, Price S (4*b) w ∧ ‖depart w‖ ≤ δ*(3*r+2*C) ∧
      ‖depart w-t • (twirl g X-X)‖ ≤ 3*r*δ := by
  obtain ⟨h,hh,hh',_⟩ := hx.path hc ht
  obtain ⟨u,hu',hp,hd⟩ := N _ hg
  obtain ⟨v,hv,hq,hf⟩ := N _ hh
  have ha : 0 ≤ δ := ht.trans he
  have hb := (le_div_iff₀ (by have := secondConst_nn hc';positivity)).mp hr
  have hil := single_twist ht he hδ hy hu hh' hd hf
  have hi : ‖depart ⁅u,v⁆ - t • (twirl g X-X)‖ ≤ 3*r*δ := by
    linarith only [hil,mul_le_mul_of_nonneg_left hb ha,sq_nonneg δ]
  refine ⟨⁅u,v⁆,?_,hp.twist hq,?_,hi⟩
  · rw [commutatorElement_def]
    exact H.mul_mem (H.mul_mem (H.mul_mem hu' hv) (H.inv_mem hu')) (H.inv_mem hv)
  have h1 : ‖twirl g X-X‖ ≤ 2*C := (norm_sub_le _ _).trans (by
    rw [LinearIsometry.norm_map];linarith)
  linarith only [retract ⁅u,v⁆ t (twirl g X-X) ht,hi,mul_le_mul he h1 (norm_nonneg _) ha]

lemma sum_norm_price {d f : ℝ}
    (hδ : 0 ≤ δ) (hle : δ ≤ r/((d*f)^2+1)) :
    (d*(δ*f))^2 ≤ r*δ := by
  have hb := (le_div_iff₀ (by positivity)).mp hle
  linarith only [mul_le_mul_of_nonneg_left hb hδ,sq_nonneg δ]

end SimilarityDimension
