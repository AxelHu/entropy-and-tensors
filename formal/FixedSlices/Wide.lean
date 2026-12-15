import FixedSlices.Flag
import FixedSlices.Encoding

/-! Dense packs: many separated maps and many maps over each exact quotient label. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]


namespace Pack

variable {D : SIFS A E} (p : Pack D B) (V : Submodule ℝ E)

def pile (x : B) : Finset B :=
  univ.filter (fun y => ∀ z, p.map y z - p.map x z ∈ V)

def Wide (d t : ℝ) :=
  Real.exp ((d-t)*p.length) ≤ Fintype.card B ∧
  ∀ x, Real.exp (((finrank ℝ V:ℝ)-t)*p.length) ≤ (p.pile V x).card

end Pack

namespace Encoding
variable {D : SIFS A E} {S : SIFS B E} {n : ℕ}
    (e : Encoding D S n) (hn : 0 < n) {X : Set E} {d t : ℝ}
    {V : Submodule ℝ E} (h : S.Stable V)
    (w : W B n) (s : Finset (W B n))

include hn e in
lemma whole (hk : IsCompact X) (hx : X.Nonempty)
    (ha : ∀ a, Set.MapsTo (D.letter a) X X) (hd : 0 ≤ d)
    (he : dimH X ≤ ENNReal.ofReal d)
    (hs : ∀ x ∈ s, Paint.key S (gap D) x = Paint.key S (gap D) w)
    (hi : Set.InjOn S.Q (↑s : Set (W B n))) :
    (s.card:ℝ) ≤ Real.exp (d*S.ell w) := by
  rcases s.eq_empty_or_nonempty with h'|h'
  · simpa only [h',card_empty,Nat.cast_zero] using (Real.exp_pos (d*S.ell w)).le
  haveI : Nonempty ↥s := h'.to_subtype
  have hc := (e.pack hn w s hs hi).cap hk hx ha hd he
  rw [Fintype.card_coe] at hc
  exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (card_pos.mpr h'))).mp hc

include hn e in
lemma group (hv : D.Stable V)
    (hs : ∀ x ∈ s, Paint.key S (gap D) x = Paint.key S (gap D) w ∧
      (S.down V h).F x = (S.down V h).F w)
    (hi : Set.InjOn S.Q (↑s : Set (W B n))) :
    (s.card:ℝ) ≤ Real.exp ((finrank ℝ V:ℝ)*S.ell w) := by
  rcases s.eq_empty_or_nonempty with h'|h'
  · simp [h',(Real.exp_pos _).le]
  haveI : Nonempty ↥s := h'.to_subtype
  let p := e.pack hn w s (fun x hx => (hs x hx).1) hi
  have hp (x : ↥s) : p.map x = S.F x.val := e.eq x
  have hc := p.cap_label hv (by
    intro x y z
    rw [hp,hp,←S.eval_word,←S.eval_word]
    exact (S.same_coset V h _ _).mp (((hs _ x.2).2).trans (hs _ y.2).2.symm) _)
  rw [Fintype.card_coe] at hc
  exact (Real.log_le_iff_le_exp (Nat.cast_pos.mpr (card_pos.mpr h'))).mp hc

include hn in
lemma wide (hs : Buckets.Valid (Paint.key S (gap D)) (S.down V h).F S.Q
    (fun x => Real.exp (((finrank ℝ V:ℝ)-t)*S.ell x)) w s)
    (hbig : Real.exp ((d-t)*S.ell w) < s.card) :
    (e.pack hn w s hs.1 hs.2.1).Wide V d t := by
  let p := e.pack hn w s hs.1 hs.2.1
  refine ⟨?_,?_⟩
  · rw [Fintype.card_coe]; exact hbig.le
  intro x
  have hc := hs.2.2 x.val x.2
  have hl : S.ell x.val = p.length :=
    congrArg (fun a => -Real.log a) (Paint.equal _ _ (hs.1 _ x.2))
  dsimp only at hc
  rw [hl] at hc
  refine hc.trans (Nat.cast_le.mpr ?_)
  refine card_le_card_of_surjOn (fun a : ↥s => a.val) ?_
  intro y hy
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  refine ⟨⟨y,hy⟩,?_,rfl⟩
  refine mem_filter.mpr ⟨mem_univ _,fun z => ?_⟩
  have hm (a : ↥s) : p.map a = S.F a.val := e.eq a
  change p.map ⟨y,hy⟩ z - p.map x z ∈ V
  rw [hm,hm,←S.eval_word,←S.eval_word]
  exact (S.same_coset V h _ _).mp he _

end Encoding
end FixedSlices
