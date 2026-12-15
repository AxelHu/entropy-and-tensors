import CriticalSlices.TwoRates
import FixedSlices.Encoding

/-! Tag by type and by residues in both grids. -/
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
variable {D : SIFS A E} (S : SIFS B E) (V : Space E) (m : ℕ) {n : ℕ}


abbrev Code (B E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m n : ℕ) :=
  Paint.Code B E m n × Hue E m

def key (x : W B n) : Code B E m n :=
  (Paint.key S m x,color m (shadow V (S.P x)))

lemma fixed {x y : W B n} (he : key S V m x = key S V m y) : S.L x = S.L y :=
  Paint.equal _ _ (Prod.mk.inj he).1

lemma well_defined (hm : (finrank ℝ E:ℝ) ≤ m) (x y : W B n)
    (he : key S V m x = key S V m y) (hq : S.Q x = S.Q y) :
    S.projectQ V x = S.projectQ V y := by
  by_contra h
  have hu := color_far (Prod.mk.inj he).2 h
  rw [←map_sub] at hu
  exact hu.not_ge ((shadow_bound _ _).trans ((bucket_bound hq).trans hm))

lemma cheap {δ : ℝ} (h : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, Real.log (Fintype.card (Code B E m n)) < δ*n := by
  filter_upwards [Paint.cheap m B E (half_pos h),
    small_fixed (Real.log (Fintype.card (Hue E m))) (half_pos h)] with n h₁ h₂
  unfold Code
  rw [Fintype.card_prod,Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  linarith only [h₁,h₂]

def low (b : ℝ) (x : W B n) :=
  Grid.sparse (key S V m) (S.projectQ V) S.Q S.ell b x

lemma low_card {b : ℝ} {x : W B n} (hl : low S V m b x)
    {C : Type*} (g : C → W B n) (s : Finset C) (hi : Set.InjOn (S.Q ∘ g) ↑s)
    (hs : ∀ y ∈ s, key S V m (g y) = key S V m x ∧ S.projectQ V (g y) = S.projectQ V x) :
    (s.card:ℝ) ≤ Real.exp (b * S.ell x) :=
  Grid.fiber (key S V m) (S.projectQ V) S.Q S.ell b x hl g s hi hs

omit [FiniteDimensional ℝ E] in
lemma m_ge (D : SIFS A E) : (finrank ℝ E:ℝ) ≤ gap D := by
  unfold gap
  push_cast
  linarith [Nat.cast_nonneg (α:=ℝ) D.radius]

end Stripe
end FixedSlices
