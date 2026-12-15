import FixedSlices.Growth
import FixedSlices.Schedule
import FixedSlices.Tail

/-! Time sharing with one bounded optional letter. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


namespace Block
variable (D : SIFS A E) (p : Block A B) (q : Block A C) (a b : ℝ)

abbrev DrawPair (B C A : Type u) (a b : ℝ) (n : ℕ) :=
  (W B (runs a n) × W C (runs b n)) × Option A

def mix (n : ℕ) : Block A (DrawPair B C A a b n) :=
  ((p.multi (runs a n)).plus (q.multi (runs b n))).plus (guard D)

lemma mix_marked (n : ℕ) : (p.mix D q a b n).Marked := marked _ _

lemma mix_real (hp : p.RealCode) (ha : 0 < a) :
    ∀ᶠ n in atTop, (p.mix D q a b n).RealCode := by
  filter_upwards [(runs_top ha).eventually (eventually_gt_atTop (0:ℕ))] with n hn
  exact real_plus _ _ (real_plus _ _ (p.real_multi hp hn))

lemma mix_time (ha : 0 < a) (hb : 0 < b) :
    Tendsto (fun n => (p.mix D q a b n).dur D / ticks n) atTop
      (𝓝 (a*p.dur D+b*q.dur D)) := by
  have he := (((runs_limit ha).mul_const (p.dur D)).add
    ((runs_limit hb).mul_const (q.dur D))).add (fixed_cost ((guard D).dur D))
  simpa only [mix,dur_plus,dur_multi,add_div,mul_div_right_comm,add_zero] using he

lemma mix_credit (n : ℕ) :
    (runs a n:ℝ)*p.credit + (runs b n:ℝ)*q.credit ≤ (p.mix D q a b n).credit := by
  unfold mix
  rw [credit_plus,credit_plus]
  exact (add_le_add (p.credit_multi _) (q.credit_multi _)).trans
    (le_add_of_nonneg_right (guard D).credit_nn)

lemma mix_gain (ha : 0 < a) (hb : 0 < b) {d : ℝ}
    (h : d * (a*p.dur D+b*q.dur D) < a*p.credit+b*q.credit) :
    ∀ᶠ n in atTop, d * (p.mix D q a b n).dur D < (p.mix D q a b n).credit := by
  have he := ((runs_limit ha).mul_const p.credit).add ((runs_limit hb).mul_const q.credit)
  have ht := (p.mix_time D q a b ha hb).const_mul d
  filter_upwards [ht.eventually_lt he h,eventually_gt_atTop (0:ℕ)] with n hn hpos
  apply lt_of_lt_of_le _ (p.mix_credit D q a b n)
  apply (div_lt_div_iff_of_pos_right (ticks_pos hpos)).mp
  simpa only [←mul_div_assoc,div_mul_eq_mul_div,add_div] using hn

variable [FiniteDimensional ℝ E]
lemma mix_read (V : Submodule ℝ E) (hs : D.Stable V) (n : ℕ) :
    (p.multi (runs a n)).read D V + (q.multi (runs b n)).read D V - 2*D.toll ≤
    (p.mix D q a b n).read D V := by
  let r := p.multi (runs a n)
  let s := q.multi (runs b n)
  change r.read D V + s.read D V - _ ≤ ((r.plus s).plus (guard D)).read D V
  linarith only [r.read_plus D V s hs,(r.plus s).read_plus D V (guard D) hs,(guard D).read_nn D V]

end Block
end FixedSlices
