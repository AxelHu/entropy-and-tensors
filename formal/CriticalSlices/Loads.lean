import CriticalSlices.Budget

/-! Counting distinct fine labels over a coarse one in a fixed-cost cell. -/
noncomputable section
namespace FixedSlices.Grid
open Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
variable {Ω I J Q : Type*} [Fintype Ω] (k : Ω → I) (g : Ω → J) (q : Ω → Q)
    (L : Ω → ℝ) (b : ℝ)

def rows (x : Ω) := ((univ.filter fun y => k y = k x ∧ g y = g x).image q)

def sparse (x : Ω) : Bool := decide (((rows k g q x).card : ℝ) ≤ Real.exp (b * L x))

lemma mem_rows {x y : Ω} :
    q y ∈ rows k g q x ↔ ∃ z, k z = k x ∧ g z = g x ∧ q z = q y := by
  simp [rows,and_assoc]

lemma fiber (x : Ω) (h : sparse k g q L b x) {B : Type*} (f : B → Ω)
    (s : Finset B) (hi : Set.InjOn (q ∘ f) ↑s)
    (hs : ∀ y ∈ s, k (f y) = k x ∧ g (f y) = g x) :
    (s.card:ℝ) ≤ Real.exp (b * L x) := by
  have he := of_decide_eq_true h
  rw [←card_image_of_injOn hi]
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) he
  intro i hi'
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hi'
  exact (mem_rows _ _ _).mpr ⟨f y,(hs _ hy).1,(hs _ hy).2,rfl⟩

lemma dense {a : ℝ} (hkg : ∀ y z, k y = k z → q y = q z → g y = g z)
    (ht : ∀ x y, k x = k y → L x = L y)
    (hc : ∀ x (s : Finset Ω), (∀ y ∈ s, k y = k x) → Set.InjOn q ↑s →
      (s.card:ℝ) ≤ Real.exp (a*L x)) (x : Ω) (s : Finset Ω)
    (hg : ∀ y ∈ s, k y = k x ∧ sparse k g q L b y = false)
    (hi : Set.InjOn g ↑s) :
    (s.card:ℝ) ≤ Real.exp ((a-b)*L x) := by
  let t := univ.filter fun y => k y = k x
  obtain ⟨u,hu,hiu,hc'⟩ := transversal q t
  have ub := hc x u (fun y hy => (mem_filter.mp (hu hy)).2) hiu
  have he : s.biUnion (rows k g q) ⊆ u.image q := by
    intro i h
    obtain ⟨y,hy,h⟩ := mem_biUnion.mp h
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    apply mem_image.mpr
    exact hc' z (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2.1.trans (hg _ hy).1⟩)
  have hds : (s : Set Ω).PairwiseDisjoint (rows k g q) := by
    intro y hy z hz hne
    apply disjoint_left.mpr
    intro i hi' hj
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hi'
    obtain ⟨v,hv,e⟩ := mem_image.mp hj
    obtain ⟨u₁,u₂⟩ := (mem_filter.mp hw).2
    obtain ⟨v₁,v₂⟩ := (mem_filter.mp hv).2
    have h₁ := u₁.trans ((hg _ hy).1.trans ((hg _ hz).1.symm.trans v₁.symm))
    exact hne (hi hy hz (u₂.symm.trans ((hkg w v h₁ e.symm).trans v₂)))
  have hb := card_le_card he
  rw [card_biUnion hds,card_image_of_injOn hiu] at hb
  rw [sub_mul,Real.exp_sub,le_div_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ ((Nat.cast_le.mpr hb).trans ub)
  rw [Nat.cast_sum,←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro y hy
  obtain ⟨hk,hu'⟩ := hg y hy
  have hn := not_le.mp (of_decide_eq_false hu')
  rw [ht y _ hk] at hn
  exact hn.le

end FixedSlices.Grid
