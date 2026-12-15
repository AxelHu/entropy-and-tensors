import CriticalSlices.Repeated
import CriticalSlices.Slim
import FixedSlices.Wide

/-! The dichotomy is uniform over all original words, not just typical ones. -/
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
open MeasureTheory
variable {D : SIFS A E} {X : Set E} {V : Space E} {d ε : ℝ}

def bad (D : SIFS A E) (V : Space E) (ε : ℝ) (n : ℕ) (x : W A n) :=
  low D V (gap D) (finrank ℝ V-ε) x = true

def good (D : SIFS A E) (V : Space E) (ε : ℝ) (n : ℕ) (x : W A n) :=
  low D V (gap D) (finrank ℝ V-ε) x = false

lemma bad_quota (h : Flat D d V) (hv : D.Stable V) (hd : 0 ≤ d)
    (hs : d*D.chi < D.μ.H id) (hε : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ ∀ᶠ n in atTop, Quota D V ⊥ (bad D V ε) (d-u) n := by
  obtain ⟨u,hu,hc⟩ := h.budget hv hd hs ε hε
  refine ⟨u,hu,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),
    small_fixed D.toll (mul_pos (by positivity : 0 < ε/3) D.low_pos)] with n hn ht
  intro x s he hi
  rcases s.eq_empty_or_nonempty with h₀|h₀
  · simp [h₀,(Real.exp_pos _).le]
  letI : Nonempty ↥s := h₀.to_subtype
  have hi' : Set.InjOn D.Q (↑s : Set (W A n)) := by
    intro y hy z hz e
    exact hi hy hz (by simpa only [SIFS.projectQ,shadow_bot,SIFS.Q] using e)
  let p := (Encoding.base D n).pack hn x s (fun y hy => (Prod.mk.inj (he _ hy).1).1) hi'
  have hu' : D.toll ≤ ε/3*p.length := by
    change D.toll ≤ ε/3*D.ell x
    linarith only [ht,mul_le_mul_of_nonneg_left (D.low_le x) (by positivity : 0 ≤ ε/3)]
  have hb : p.Slim V (finrank ℝ V-ε) := slim (Encoding.base D n) hn x s he hi'
  have ha := hc p (n:=n) (fun y => List.length_ofFn) hu' hb.1
  rw [Fintype.card_coe] at ha
  exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (card_pos.mpr h₀))).mp ha

lemma good_quota (hk : IsCompact X) (hx : X.Nonempty)
    (ha : ∀ a, Set.MapsTo (D.letter a) X X) (hd : 0 ≤ d)
    (he : dimH X ≤ ENNReal.ofReal d) (V : Space E) (ε : ℝ) :
    ∀ᶠ n in atTop, Quota D V V (good D V ε) (d-(finrank ℝ V-ε)) n := by
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  intro x s hs hi
  refine Grid.dense (key D V (gap D)) (D.projectQ V) D.Q D.ell (finrank ℝ V-ε)
    (well_defined D V _ (m_ge D))
    (fun x y h => congrArg (fun r => -Real.log r) (fixed D V _ h))
    (fun w t ht => (Encoding.base D n).whole hn w t hk hx ha hd he
      (fun y hy => (Prod.mk.inj (ht y hy)).1)) x s hs hi

end Stripe
end FixedSlices
