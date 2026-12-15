import FixedSlices.PriceTest

/-! Passing all the fixed finite tests along a common subsequence. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

variable {D : SIFS A E} {d : ℝ}
namespace Plan
variable (i j : Plan D d)

def Fits (a b z : ℝ) (n : ℕ) (V : Submodule ℝ E) :=
  (i.p.multi (runs a n)).read D V + (j.p.multi (runs b n)).read D V - 3*D.toll ≤
    (z-finrank ℝ V) * (i.p.mix D j.p a b n).dur D

lemma fits_limit {a b z : ℝ} (ha : 0 < a) (hb : 0 < b)
    {V : Submodule ℝ E} (hv : D.Stable V) (W : ℕ → Submodule ℝ E)
    (hs : ∀ n, D.Stable (W n)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (h : Tendsto (fun n => shadow (W n)) atTop (𝓝 (shadow V)))
    (hr : ∀ᶠ n in atTop, finrank ℝ (W n) = finrank ℝ V)
    (he : ∀ᶠ n in atTop, i.Fits j a b z (φ n) (W n)) :
    a*(i.sys.down V ((i.stable V).mpr hv)).s + b*(j.sys.down V ((j.stable V).mpr hv)).s ≤
      (z-finrank ℝ V)*(a*i.p.dur D + b*j.p.dur D) := by
  have ht := ((i.test_limit V hv).const_mul a).add ((j.test_limit V hv).const_mul b)
  refine le_of_tendsto ht ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have hl := ((((runs_limit ha).mul_const (i.test V m)).add
    ((runs_limit hb).mul_const (j.test V m))).sub (fixed_cost (3*D.toll))).comp hφ.tendsto_atTop
  rw [sub_zero] at hl
  have hu := ((i.p.mix_time D j.p a b ha hb).const_mul (z-finrank ℝ V)).comp hφ.tendsto_atTop
  refine le_of_tendsto_of_tendsto hl hu ?_
  filter_upwards [i.test_lower V h hs hφ a hm,j.test_lower V h hs hφ b hm,
    hr,he,hφ.tendsto_atTop.eventually (eventually_gt_atTop (0:ℕ))] with n h₁ h₂ hn he' hn'
  unfold Fits at he'
  rw [hn] at he'
  have h₃ := div_le_div_of_nonneg_right ((sub_le_sub (add_le_add h₁ h₂) le_rfl).trans he')
    (ticks_pos hn').le
  simpa only [Function.comp_apply,add_div,sub_div,div_mul_eq_mul_div,←mul_div_assoc] using h₃

end Plan
end FixedSlices
