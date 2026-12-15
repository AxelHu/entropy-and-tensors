import CriticalSlices.Stripe

/-! A sublinear price of tags permits an exponentially cheap cover. -/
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
open MeasureTheory Metric
variable (D : SIFS A E) (V R : Space E) (f : ∀ n : ℕ, W A n → Prop)
    {n : ℕ} {b a K : ℝ}


def Quota (b : ℝ) (n : ℕ) := ∀ x (s : Finset (W A n)),
    (∀ y ∈ s, key D V (gap D) y = key D V (gap D) x ∧ f n y) →
    Set.InjOn (D.projectQ R) (↑s : Set (W A n)) →
    (s.card:ℝ) ≤ Real.exp (b * D.ell x)

def sample (c : Code A E (gap D) n) := (transversal (D.projectQ R)
  (univ.filter fun x : W A n => key D V (gap D) x = c ∧ f n x)).choose

lemma sampled (c : Code A E (gap D) n) :
    (∀ x ∈ sample D V R f c, key D V (gap D) x = c ∧ f n x) ∧
    Set.InjOn (D.projectQ R) (↑(sample D V R f c) : Set (W A n)) ∧
    ∀ x : W A n, key D V (gap D) x = c → f n x →
      ∃ y ∈ sample D V R f c, D.projectQ R y = D.projectQ R x := by
  obtain ⟨hs,hi,hh⟩ := (transversal (D.projectQ R)
    (univ.filter fun x : W A n => key D V (gap D) x = c ∧ f n x)).choose_spec
  exact ⟨fun _ hx => (mem_filter.mp (hs hx)).2,hi,
    fun x hx hy => hh x (mem_filter.mpr ⟨mem_univ _,hx,hy⟩)⟩

abbrev Tokens (n : ℕ) :=
  Σ c : Code A E (gap D) n, ↥(sample D V R f c)

def ballAt (K : ℝ) (i : Tokens D V R f n) :=
  closedBall (shadow R (D.B i.2.val)) (D.L i.2.val * K)

lemma width (K : ℝ) (i : Tokens D V R f n) :
    ediam (ballAt D V R f K i) ≤ ENNReal.ofReal (D.L i.2.val * (2*K)) := by
  refine ediam_le_of_forall_dist_le fun x hx y hy => ?_
  have h₁ : dist x (shadow R (D.B i.2.val)) ≤ D.L i.2.val * K := mem_closedBall.mp hx
  have h₂ : dist y (shadow R (D.B i.2.val)) ≤ D.L i.2.val * K := mem_closedBall.mp hy
  linarith [dist_triangle_right x y (shadow R (D.B i.2.val))]

lemma hit (w : W A n) (hw : f n w) (z : E) (hz : ‖z‖+finrank ℝ E ≤ K) :
    ∃ i : Tokens D V R f n, shadow R (D.F w z) ∈ ballAt D V R f K i := by
  let c := key D V (gap D) w
  obtain ⟨hl,_,ht⟩ := sampled D V R f c
  obtain ⟨v,hv,hq⟩ := ht w rfl hw
  have h := fixed D V _ (show key D V (gap D) v = key D V (gap D) w from (hl _ hv).1)
  refine ⟨⟨c,v,hv⟩,?_⟩
  change shadow R (D.F w z) ∈ closedBall (shadow R (D.B v)) (D.L v*K)
  have he : cellAt (D.L w) (shadow R (D.B w)) = cellAt (D.L w) (shadow R (D.B v)) := by
    simpa only [SIFS.projectQ,SIFS.P,h,cellAt,map_smul] using hq.symm
  have hp := cell_bound (D.Lpos w) he
  rw [mem_closedBall,h]
  apply (dist_triangle _ (shadow R (D.B w)) _).trans
  rw [dist_eq_norm,←map_sub,dist_eq_norm]
  refine (add_le_add (shadow_bound _ _) hp).trans ?_
  rw [←D.F_zero w,D.F_dist,sub_zero,←mul_add]
  exact mul_le_mul_of_nonneg_left hz (D.Lpos _).le

end Stripe
end FixedSlices
