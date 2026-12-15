import SimilarityDimension.Screen
import SimilarityDimension.Recognition

/-! One guard length and one finite precision simultaneously over any finite interval of grid levels. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Real Metric Topology Filter
variable {a b s t h R C α β : ℝ} {X Y : W A m → E}

open Module
variable [FiniteDimensional ℝ E]

variable {H : Subgroup (Spin E)} {δ c L : ℝ} {k : ℕ}

variable {D} {z : E} {η M : ℝ}

variable {g j l f : ℕ} {τ : ℝ} {x y u v : W A n} {V : Submodule ℝ E}

variable {d K : ℝ}

variable {J W₀ : ℝ} {M₀ i T : ℕ}

lemma octave_le (hi : i ≤ j) : octave i ≤ octave j :=
  mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) octave_pos.le

omit [FiniteDimensional ℝ E] in
lemma offset_range (hi : (g:ℝ)*D.high ≤ octave j) (w : W A g) :
    0 ≤ offset j (D.L w) ∧ offset j (D.L w) ≤ octave j := by
  unfold offset
  have h₁ := (D.le_high w).trans hi
  have h₂ := D.ell_nn w
  unfold ell at h₁ h₂
  exact ⟨by linarith, by linarith⟩

lemma schedule_runs (hscan : ∀ l ≥ M₀, D.Scans H K τ l)
    (hk : 0 ≤ K) (hi : ((f+k:ℕ):ℝ)*D.high ≤ octave i)
    (hp : 0 ≤ W₀) (hw : J*(1+log ((n:ℝ)+3))*(log 4/4) ≤ W₀)
    (h₁ : K*W₀ ≤ f) (h₂ : D.Compares H k (exp (3*W₀)) (exp (-W₀))) (T : ℕ) :
    ∃ m t, D.Runs (active H) n i (f+k) T m t τ M₀ J := by
  let t := n*D.high+octave (i+T)+2*W₀+4*D.high
  obtain ⟨m,hm⟩ := exists_nat_ge (t/D.low)
  have ht := (div_le_iff₀ D.low_pos).mp hm
  refine ⟨m,t,by unfold t;linarith [octave_nn (i+T),D.high_pos],ht,?_⟩
  intro j hj hj' l hl he hl'
  have hb : grain l ≤ W₀ := (mul_le_mul_of_nonneg_right hl' (by linarith [octave_pos])).trans hw
  refine hscan l hl f k n j m t he ((mul_le_mul_of_nonneg_left hb hk).trans h₁)
    (Compares.weaken D h₂ (exp_le_exp.mpr (by linarith)) (exp_le_exp.mpr (neg_le_neg hb))) ?_ ?_
  · unfold t; linarith [octave_le hj'.le,D.high_pos]
  intro G
  obtain ⟨hu,hv⟩ := offset_range (hi.trans (octave_le hj)) G
  refine ⟨hu,grain_nn _,le_trans ?_ ht⟩
  unfold t
  linarith [octave_le hj'.le,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) D.high_pos.le]

end SIFS

end SimilarityDimension
