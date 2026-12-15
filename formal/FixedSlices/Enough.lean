import FixedSlices.Wide

/-! The exact quotient rate makes the two entropy tests succeed simultaneously. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

namespace Encoding
variable {D : SIFS A E} {S : SIFS B E} {n : ℕ}


variable {V : Submodule ℝ E} (h : S.Stable V) {d t : ℝ}

def Enough (S : SIFS B E) (h : S.Stable V) (m : ℕ) (d t : ℝ) (n : ℕ) :=
  (d + (finrank ℝ V:ℝ) - t) * ((n:ℝ)*S.chi) +
      2*((S.law n).H (Paint.key S m) + Real.log 2) + (S.down V h).exactH n <
    2 * S.reading n

lemma enough (m : ℕ) (ht : 0 < t) (hd : d-t/8 < S.dim)
    (hr : (finrank ℝ V:ℝ) + (S.down V h).rate / S.chi ≤ d+t/8) :
    ∀ᶠ n in atTop, Enough S h m d t n := by
  let K : ℝ := finrank ℝ V
  let Q := S.down V h
  have hu : (d+K-t/2)*S.chi < 2*S.s-Q.rate := by
    rw [SIFS.dim,lt_div_iff₀ S.chi_pos] at hd
    have hq : Q.rate ≤ (d + t/8 - K)*S.chi :=
      (div_le_iff₀ S.chi_pos).mp (le_sub_iff_add_le'.mpr hr)
    linarith only [hq,hd,mul_pos ht S.chi_pos]
  have hh := ((S.reading_limit.const_mul 2).sub Q.exact_limit).eventually_const_lt hu
  have hp : 0 < t*S.chi/8 := by have := S.chi_pos; positivity
  filter_upwards [hh,Paint.cheap m B E hp,small_fixed (Real.log 2) hp,
    eventually_gt_atTop (0:ℕ)] with n hs hb hc hn
  change (d+K-t/2)*S.chi < 2*(S.reading n/n) - Q.exactH n/n at hs
  rw [←mul_div_assoc,←sub_div,lt_div_iff₀ (Nat.cast_pos.mpr hn)] at hs
  have he := ((S.law n).H_code (Paint.key S m) (Paint.key S m)
    (fun _ _ e => e)).trans_lt hb
  change (d+K-t)*((n:ℝ)*S.chi) + 2*((S.law n).H (Paint.key S m) + Real.log 2) +
      Q.exactH n < 2*S.reading n
  linarith only [hs,he,hc]

theorem extract (e : Encoding D S n) (hn : 0 < n) {X : Set E} (hk : IsCompact X)
    (hx : X.Nonempty) (ha : ∀ a, Set.MapsTo (D.letter a) X X)
    (hd : 0 ≤ d) (he : dimH X ≤ ENNReal.ofReal d)
    (hv : D.Stable V) (hh : Enough S h (gap D) d t n) :
    ∃ (C : Type u) (_ : Fintype C) (p : Pack D C), n*S.low ≤ p.length ∧ p.Wide V d t := by
  let k := Paint.key S (gap D) (n:=n)
  let g := (S.down V h).F (n:=n)
  let r (x : W B n) := Real.exp (((finrank ℝ V:ℝ)-t)*S.ell x)
  by_cases hn' : ∀ x s, Buckets.Valid k g S.Q r x s →
      (s.card:ℝ) ≤ Real.exp ((d-t)*S.ell x)
  · have hc := Buckets.charge k g S.Q (S.law n) S.ell S.L
      (fun x y h' => congrArg (fun a => -Real.log a) (Paint.equal _ _ h'))
      (fun x s => e.whole hn x s hk hx ha hd he) (fun x s => e.group hn h x s hv) hn'
    rw [S.ell_mean] at hc
    exact (hh.not_ge hc).elim
  push Not at hn'
  obtain ⟨x,s,hs,hb⟩ := hn'
  exact ⟨↥s,inferInstance,e.pack hn x s hs.1 hs.2.1,S.low_le _,e.wide hn h x s hs hb⟩

end Encoding
end FixedSlices
