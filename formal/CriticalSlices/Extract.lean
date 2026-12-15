import CriticalSlices.Crossing
import FixedSlices.Wide

/-! High-entropy parent windows furnish full-rate packs with unusually
few admissible children in each projected cell. -/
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
variable {D : SIFS A E} {S : SIFS B E} {n : ℕ} {d b t θ : ℝ} {X : Set E}
    {V : Space E}

lemma extract (e : Encoding D S n) (hn : 0 < n) (hk : IsCompact X)
    (hx : X.Nonempty) (ha : ∀ a, Set.MapsTo (D.letter a) X X)
    (hd : 0 ≤ d) (he : dimH X ≤ ENNReal.ofReal d)
    (hθ : 0 < θ) (ht : θ*b ≤ t) (hh : Crosses S V (gap D) d b θ n) :
    ∃ (C : Type u) (_ : Fintype C) (p : Pack D C), n*S.low ≤ p.length ∧ p.Slim V b ∧
      Real.exp ((d-t)*p.length) ≤ Fintype.card C := by
  let k := key S V (gap D) (n:=n)
  let g := S.projectQ V (n:=n)
  by_cases h : ∀ x (s : Finset (W B n)), (∀ y ∈ s, k y = k x ∧ low S V (gap D) b y) →
      Set.InjOn S.Q (↑s : Set (W B n)) → (s.card:ℝ) ≤ Real.exp ((d-t)*S.ell x)
  · have hc := Grid.charge k g S.Q S.ell b (S.law n) S.L (a:=d)
      (fun w => (mul_nonneg (Nat.cast_nonneg _) S.low_pos.le).trans (S.low_le w)) hθ ht
      (well_defined _ _ _ (m_ge D))
      (fun x y he' => congrArg (fun r => -Real.log r) (fixed S V _ he'))
      (fun x s hs => e.whole hn x s hk hx ha hd he (fun y hy => (Prod.mk.inj (hs y hy)).1)) h
    rw [S.ell_mean] at hc
    exact (hh.not_ge hc).elim
  push Not at h
  obtain ⟨x,s,hs,hi,hb⟩ := h
  refine ⟨↥s,inferInstance,e.pack hn x s (fun y hy => (Prod.mk.inj (hs y hy).1).1) hi,
    S.low_le _,slim e hn x s hs hi,?_⟩
  rw [Fintype.card_coe]
  exact hb.le

end Stripe
end FixedSlices
