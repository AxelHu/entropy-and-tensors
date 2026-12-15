import SimilarityDimension.Velocity

/-! Discrete Taylor arcs: a uniformly small segment with many distinct points at the finer scale. -/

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

open Real
variable {s d R Q τ : ℝ} {z : E} {m : ℕ}


structure ShortArc (H : Subgroup (Spin E)) (z : E) (R Q s : ℝ) (m : ℕ) where
  g : Fin m → Spin E
  v : E
  c : Fin m → ℝ
  mem : ∀ i, g i ∈ H
  live : v ≠ 0
  near : ∀ i, ‖g i z - (z + c i • v)‖ ≤ s^2*R
  reach : ∀ i, ‖c i • v‖ ≤ s*R
  spaced : ∀ i j, i ≠ j → Q*s^2 < ‖c i • v - c j • v‖

lemma Jet.arc (hx : Jet H X) (hc : IsClosed (H : Set (Spin E))) (hb : ‖X‖ ≤ 1)
    (hz : ‖z‖ ≤ R) (h0 : X z ≠ 0)
    (hd : 0 ≤ d) (hd' : d*‖X z‖ > Q*s^2)
    (hm : ∀ i : Fin m, (i.val:ℝ)*d ≤ s) :
    Nonempty (ShortArc H z R Q s m) := by
  let c (i : Fin m) := (i.val:ℝ)*d
  have hp (i : Fin m) : 0 ≤ c i := by unfold c;positivity
  choose g hg hh _ using fun i => hx.path hc (hp i)
  refine ⟨⟨g,X z,c,hg,h0,fun i => ?_,fun i => ?_,fun i j hij => ?_⟩⟩
  · have h : g i z-(z+c i • X z) = (depart (g i)-c i • X) z := by
      simp only [depart,ContinuousLinearMap.sub_apply,mat_apply,ContinuousLinearMap.one_apply,
        ContinuousLinearMap.smul_apply]
      abel
    rw [h]
    have ht := (mul_le_of_le_one_right (hp i) hb).trans (hm i)
    exact ((depart (g i)-c i • X).le_opNorm _).trans
      (mul_le_mul ((hh i).trans (pow_le_pow_left₀ (mul_nonneg (hp i) (norm_nonneg _)) ht 2))
        hz (norm_nonneg _) (sq_nonneg _))
  · have h := hp i
    rw [norm_smul,Real.norm_of_nonneg h]
    have ht := (X.le_opNorm z).trans ((mul_le_of_le_one_left (norm_nonneg z) hb).trans hz)
    exact mul_le_mul (hm i) ht (norm_nonneg _) (h.trans (hm i))
  rw [←sub_smul,norm_smul,Real.norm_eq_abs]
  refine hd'.trans_le (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  rcases lt_or_gt_of_ne hij with h|h
  · have hi : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from h)
    exact le_trans (by unfold c; linarith only [mul_le_mul_of_nonneg_right hi hd] :
      d ≤ -(c i-c j)) (neg_le_abs _)
  have hi : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val+1 ≤ i.val from h)
  exact le_trans (by unfold c; linarith only [mul_le_mul_of_nonneg_right hi hd] :
    d ≤ c i-c j) (le_abs_self _)

end SimilarityDimension
