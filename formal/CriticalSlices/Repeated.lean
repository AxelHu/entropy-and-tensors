import CriticalSlices.Cost
import CriticalSlices.Oft

/-! An event with few possible labels at each level has small projection
even if membership only recurs at an unbounded sequence of levels. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

namespace Stripe
open MeasureTheory Metric
variable (D : SIFS A E) (V R : Space E) (f : ∀ n : ℕ, W A n → Prop)
    {n : ℕ} {b a K : ℝ}

def repeats (X : Set E) :=
  {x | ∃ᶠ n : ℕ in atTop, ∃ w : W A n, f n w ∧ ∃ y ∈ X, D.F w y = x}

lemma upper {X : Set E} (hk : IsCompact X) (h : ∀ᶠ n in atTop, Quota D V R f b n)
    (ha : 0 ≤ a) (hb : b < a) :
    dimH (shadow R '' repeats D f X) ≤ ENNReal.ofReal a := by
  obtain ⟨C,hC⟩ := hk.isBounded.exists_norm_le
  let K := |C|+(finrank ℝ E:ℝ)
  have hp : 0 ≤ K := by unfold K;positivity
  have hK (x) (hx : x ∈ X) : ‖x‖ + finrank ℝ E ≤ K :=
    add_le_add_left ((hC x hx).trans (le_abs_self C)) _
  let r (n : ℕ) := ENNReal.ofReal ((Real.exp (-D.low))^n * (2*K))
  have hr : Tendsto r atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (D.shrink_zero.mul_const (2*K))
  have hm : Antitone r := by
    intro i j hij
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact pow_le_pow_of_le_one (Real.exp_pos _).le
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr D.low_pos.le)) hij
  have hδ := half_pos (mul_pos (sub_pos.mpr hb) D.low_pos)
  refine oft_bound (I:=Tokens D V R f) (fun _ => ballAt D V R f K) ha ?_ hr hm ?_
    (C:=ENNReal.ofReal ((2*K)^a)) ENNReal.ofReal_ne_top
    (ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hδ))) ?_
  · rintro _ ⟨x,hx,rfl⟩
    apply (show ∃ᶠ n : ℕ in atTop, ∃ w : W A n, f n w ∧ ∃ y ∈ X, D.F w y = x from hx).mono
    rintro n ⟨w,hw,z,hz,rfl⟩
    exact hit D V R f w hw z (hK _ hz)
  · intro n i
    exact (width D V R f K i).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (D.shrink _) (by positivity)))
  filter_upwards [h,cheap (B:=A) (E:=E) (gap D) hδ] with n h₀ h₁
  exact cost D V R f h₀ ha hb hp h₁.le

end Stripe
end FixedSlices
