import SimilarityDimension.CostedTwist
import SimilarityDimension.Shear

/-! A one-step correction with arbitrarily small relative error and a fixed word multiplier. -/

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


def opRank (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : ℝ :=
  finrank ℝ (Op E)

omit [FiniteDimensional ℝ E] in
lemma opRank_nn : 0 ≤ opRank E := by unfold opRank; positivity

lemma Net.correct_direction (N : Net H S b δ) (hc : IsClosed (H : Set (Spin E)))
    (hb : 0 ≤ b) (hr : 0 < r) (hC : 0 ≤ C) (hδ : δ ≤ 1)
    (he : δ ≤ r/(secondConst C+1))
    (hp : δ ≤ r/((opRank E*(3*r+2*C))^2+1))
    (hu : ‖depart u‖ ≤ δ) (hdir : approxDir H r u)
    {ι : Type*} [Fintype ι] (hi : Fintype.card ι ≤ finrank ℝ (Op E))
    (g : ι → Spin E) (hg : ∀ i, g i ∈ H ∧ ‖depart (g i)‖ ≤ r)
    (hs : ∀ X, Jet H X → ‖X‖ ≤ 1 → ∃ Y : ι → Op E,
      (∀ i, Jet H (Y i) ∧ ‖Y i‖ ≤ C) ∧ ∑ i, (twirl (g i) (Y i)-Y i) = X) :
    ∃ w ∈ H, Price S (4*opRank E*b) w ∧
      ‖depart w-depart u‖ ≤ (3*opRank E+2)*r*δ := by
  obtain ⟨X,hx,hx',ha⟩ := hdir
  obtain ⟨Y,hy,hY⟩ := hs _ hx hx'
  have hδ' := (norm_nonneg _).trans hu
  let A (i : ι) := ‖depart u‖ • (twirl (g i) (Y i)-Y i)
  obtain ⟨w,hw,hw',_,hw''⟩ := pack_sum A univ (by positivity : 0 ≤ δ*(3*r+2*C))
    (fun i => N.item hc hδ (norm_nonneg _) hu hC he (hg i).1 (hg i).2 (hy i).1 (hy i).2)
  have hj : ((univ : Finset ι).card:ℝ) ≤ opRank E := by
    unfold opRank
    rw [card_univ]; exact_mod_cast hi
  have ht := mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ δ*(3*r+2*C))
  have hk := (pow_le_pow_left₀ (by positivity) ht 2).trans (sum_norm_price hδ' hp)
  have hh := mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ 3*r*δ)
  have hq : ∑ i, A i = ‖depart u‖ • X := by unfold A; rw [←Finset.smul_sum,hY]
  rw [hq] at hw''
  refine ⟨w,hw,hw'.le (by linarith only [mul_le_mul_of_nonneg_right hj hb]),?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (‖depart u‖ • X) _).trans ?_
  rw [norm_sub_rev (‖depart u‖ • X)]
  linarith only [hw'',hk,hh,ha,mul_le_mul_of_nonneg_right hu hr.le]

end SimilarityDimension
