import FixedSlices.FullSlices

/-! Exact label growth at the quotient dimension, with no separation assumed in the quotient. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

open MeasureTheory
namespace Pack
variable {D : SIFS A E} (p : Pack D B) (V : Submodule ℝ E) {d t : ℝ}

def label (x : B) := fun z => shadow V (p.map x z)
def labels := univ.image (p.label V)

lemma pile_label (x y : B) :
    p.label V x = p.label V y ↔ x ∈ p.pile V y := by
  simp only [label,funext_iff,shadow_eq,pile,mem_filter,mem_univ,true_and]

lemma labels_upper [Nonempty B] {X : Set E} (hk : IsCompact X) (hn : X.Nonempty)
    (ha : ∀ a, Set.MapsTo (D.letter a) X X)
    (hd : 0 ≤ d) (he : dimH X ≤ ENNReal.ofReal d) (hw : p.Wide V d t) :
    ((p.labels V).card:ℝ) ≤ Real.exp ((d-finrank ℝ V+t)*p.length) := by
  let f := p.label V
  let b := ((finrank ℝ V:ℝ)-t)*p.length
  have hm (z : E → E) (hz : z ∈ p.labels V) :
      Real.exp b ≤ ((univ.filter fun x => f x = z).card:ℝ) := by
    obtain ⟨y,_,rfl⟩ := mem_image.mp hz
    have hi : p.pile V y ⊆ univ.filter (fun x => f x = f y) := by
      intro x hx
      exact mem_filter.mpr ⟨mem_univ _,(p.pile_label V x y).mpr hx⟩
    exact (hw.2 y).trans (Nat.cast_le.mpr (card_le_card hi))
  have hc := sum_le_sum hm
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum,sum_card_fiberwise_eq_card_filter (s:=univ) (t:=p.labels V) (g:=f)] at hc
  have hc' := hc.trans (Nat.cast_le.mpr (card_filter_le _ _))
  rw [card_univ] at hc'
  apply le_of_mul_le_mul_right _ (Real.exp_pos b)
  rw [←Real.exp_add,show (d-finrank ℝ V+t)*p.length + b = d*p.length by unfold b; ring]
  exact hc'.trans ((Real.log_le_iff_le_exp (by positivity)).mp (p.cap hk hn ha hd he))

end Pack

namespace Tower
variable {D : SIFS A E} {V : Submodule ℝ E} {d : ℝ} (s : Tower D V d)

abbrev QuotWord (n : ℕ) := ∀ i : Fin n, ↥((s.p i).labels V)

def lab (x : s.Path) (n : ℕ) : s.QuotWord n :=
  fun i => ⟨_,mem_image_of_mem ((s.p i).label V) (mem_univ (x i))⟩

lemma count {X : Set E} (hk : IsCompact X) (hn : X.Nonempty)
    (ha : ∀ a, Set.MapsTo (D.letter a) X X)
    (hd : 0 ≤ d) (he : dimH X ≤ ENNReal.ofReal d) (n : ℕ) :
    (Fintype.card (s.QuotWord n):ℝ) ≤
      Real.exp ((d-finrank ℝ V)*s.time.T n + s.time.err n) := by
  have hb (i : ℕ) : (Fintype.card ↥((s.p i).labels V):ℝ) ≤
      Real.exp ((d-finrank ℝ V+s.time.loss i)*s.time.step i) := by
    rw [Fintype.card_coe,←s.eq]
    exact (s.p i).labels_upper V hk hn ha hd he (s.rich i)
  unfold QuotWord
  rw [Fintype.card_pi,Fin.prod_univ_eq_prod_range
    (fun i => Fintype.card ↥((s.p i).labels V)),Nat.cast_prod,Pace.T,Pace.err,mul_sum,
    ←sum_add_distrib, Real.exp_sum]
  exact prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun i _ => by rw [←add_mul];exact hb i)

end Tower
end FixedSlices
