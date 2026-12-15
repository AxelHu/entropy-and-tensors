import FixedSlices.Plans

/-! Time sharing tends to at least the weighted average of the two dimensions. -/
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
variable (D : SIFS A E) (p : Block A B) (q : Block A C) {a b : ℝ}

lemma read_speed (hp : p.RealCode) (ha : 0 < a) :
    Tendsto (fun n => (p.multi (runs a n)).read D ⊥ / ticks n) atTop
      (𝓝 (a*(p.sys D hp).s)) := by
  have he := speed (f:=(p.sys D hp).reading) ha (p.sys D hp).reading_limit
  simpa only [p.read_multi D ⊥ hp,SIFS.proj_bot] using he

lemma mix_quality (hp : p.RealCode) (hq : q.RealCode) (ha : 0 < a) (hb : 0 < b) {d z : ℝ}
    (hg : d * (a*p.dur D+b*q.dur D) < a*p.credit+b*q.credit)
    (hz : z * (a*p.dur D+b*q.dur D) < a*(p.sys D hp).s+b*(q.sys D hq).s) :
    ∀ᶠ n in atTop, ∃ h : (p.mix D q a b n).RealCode,
      d*(p.mix D q a b n).dur D < (p.mix D q a b n).credit ∧
      z < ((p.mix D q a b n).sys D h).dim := by
  have he := ((p.read_speed D hp ha).add (q.read_speed D hq hb)).sub
    (fixed_cost (3*D.toll))
  rw [sub_zero] at he
  have ht := (p.mix_time D q a b ha hb).const_mul z
  filter_upwards [ht.eventually_lt he hz,eventually_gt_atTop (0:ℕ),
    p.mix_real D q a b hp ha,p.mix_gain D q a b ha hb hg] with n hn hpos h hgn
  let r := p.mix D q a b n
  refine ⟨h,hgn,?_⟩
  rw [SIFS.dim,lt_div_iff₀ (r.sys D h).chi_pos]
  apply lt_of_lt_of_le _ (r.rate_zero D h)
  have ht' : z*r.dur D < (p.multi (runs a n)).read D ⊥ +
      (q.multi (runs b n)).read D ⊥ - 3*D.toll := by
    apply (div_lt_div_iff_of_pos_right (ticks_pos hpos)).mp
    simpa only [sub_div,add_div,←mul_div_assoc,r] using hn
  change z*r.dur D < _
  linarith only [ht',p.mix_read D q a b ⊥ D.stable_bot n]

lemma obtain_plan (hp : p.RealCode) (hq : q.RealCode) (ha : 0 < a) (hb : 0 < b) {d z : ℝ}
    (hg : d * (a*p.dur D+b*q.dur D) < a*p.credit+b*q.credit)
    (hz : z * (a*p.dur D+b*q.dur D) < a*(p.sys D hp).s+b*(q.sys D hq).s) :
    ∃ i : Plan D d, z < i.sys.dim := by
  obtain ⟨n,h,hg',hz'⟩ := (p.mix_quality D q hp hq ha hb hg hz).exists
  exact ⟨⟨_,p.mix D q a b n,h,p.mix_marked D q a b n,hg'⟩,hz'⟩

end Block
end FixedSlices
