import CriticalSlices.Stripe

/-! A stripe with small projected rows is a separated pack with a local
bound on the number of siblings over each projected ball. -/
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
variable {D : SIFS A E} (p : Pack D B) (V : Space E) (b : ℝ)

def LocalCap :=
  ∀ x : B, ∀ s : Finset B, (∀ y ∈ s, p.shade V y = p.shade V x) →
    (s.card:ℝ) ≤ Real.exp (b*p.length)

def Slim := p.LocalCap V b ∧
    ∀ x y, p.shade V x ≠ p.shade V y →
      (gap D:ℝ) < ‖shadow V (center D (p.word x)) - shadow V (center D (p.word y))‖

end Pack

namespace Stripe
variable {D : SIFS A E} {S : SIFS B E} {n : ℕ} (e : Encoding D S n)
    (hn : 0 < n) {V : Space E} {b : ℝ} (w : W B n) (s : Finset (W B n))
    (hs : ∀ x ∈ s, key S V (gap D) x = key S V (gap D) w ∧ low S V (gap D) b x)
    (hi : Set.InjOn S.Q (↑s : Set (W B n)))

include hn hs hi in
lemma slim : (e.pack hn w s (fun x hx => (Prod.mk.inj (hs x hx).1).1) hi).Slim V b := by
  let p := e.pack hn w s (fun x hx => (Prod.mk.inj (hs x hx).1).1) hi
  have hc (x : s) : center D (p.word x) = S.P x.val := e.center_eq _
  have he (x : s) : p.shade V x = S.projectQ V x.val := by
    change bucket (shadow V (center D (p.word x))) = _
    rw [hc]
    rfl
  have eq (x y : s) : key S V (gap D) x.val = key S V (gap D) y.val :=
    (hs x x.2).1.trans (hs y y.2).1.symm
  change p.Slim V b
  constructor
  · intro x t ht
    have hu : p.length = S.ell x.val :=
      congrArg (fun r => -Real.log r) (fixed S V _ (hs _ x.2).1).symm
    rw [hu]
    apply low_card S V (gap D) (hs _ x.2).2 Subtype.val
    · intro y _ z _ h
      exact Subtype.ext (hi y.2 z.2 h)
    intro y hy
    exact ⟨eq _ _,(he _).symm.trans ((ht _ hy).trans (he x))⟩
  · intro x y h
    rw [he,he] at h
    rw [hc,hc]
    exact color_far (Prod.mk.inj (eq x y)).2 h

end Stripe
end FixedSlices
