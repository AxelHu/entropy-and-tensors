import FixedSlices.Perturb

/-! A strict pressure perturbation, retaining a fixed projected reading. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

namespace Block
variable (D : SIFS A E) (p : Block A B) (q : Block A C) {a b d z w : ℝ}
    (V : Submodule ℝ E)

lemma inflate (hp : p.RealCode) (hq : q.RealCode) (ha : 0 < a) (hb : 0 < b)
    (hv : D.Stable V)
    (hg : d * (a*p.dur D+b*q.dur D) < a*p.credit+b*q.credit)
    (hz : z * (a*p.dur D+b*q.dur D) < a*(p.sys D hp).s+b*(q.sys D hq).s)
    (hc : ∀ l : Plan D d, z < l.sys.dim → l.sys.costV V ≤ w) :
    a*(p.read D V - D.toll) ≤ (w-(finrank ℝ V : ℝ)) * (a*p.dur D+b*q.dur D) := by
  have he := ((runs_limit ha).mul_const (p.read D V - D.toll)).sub (fixed_cost (3*D.toll))
  rw [sub_zero] at he
  apply le_of_tendsto_of_tendsto he ((p.mix_time D q a b ha hb).const_mul (w-(finrank ℝ V : ℝ)))
  filter_upwards [p.mix_quality D q hp hq ha hb hg hz,
    eventually_gt_atTop (0:ℕ)] with n hn hpos
  obtain ⟨h,hg',hz'⟩ := hn
  let l : Plan D d := ⟨_,p.mix D q a b n,h,p.mix_marked D q a b n,hg'⟩
  have hl := hc l hz'
  have hh := (l.stable V).mpr hv
  rw [l.sys.costV_eq V hh,add_comm,←le_sub_iff_add_le,div_le_iff₀ l.sys.chi_pos] at hl
  have hu := ((p.mix D q a b n).rate_lower D V h hv hh).trans hl
  change _ - D.toll ≤ _ * (p.mix D q a b n).dur D at hu
  simp only [div_mul_eq_mul_div,←sub_div,←mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (ticks_pos hpos).le
  linarith only [hu,p.multi_lower D V hv (runs a n),p.mix_read D q a b V hv n,
    (q.multi (runs b n)).read_nn D V]

end Block
end FixedSlices
