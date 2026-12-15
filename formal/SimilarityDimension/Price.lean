import SimilarityDimension.Derived

/-! A word-price certificate in universal subadditive gauges; no choice of spelling is needed. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
open Module Filter Topology Metric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {K : Subgroup (Spin E)} {X Y : Op E} {t : ℝ}

variable {H : Subgroup (Spin E)} {r : ℝ}

open scoped commutatorElement
variable {δ C b : ℝ} {u v g h : Spin E} {S : Set (Spin E)}

structure Toll (S : Set (Spin E)) (p : Spin E → ℝ) : Prop where
  unit : p 1 = 0
  mul : ∀ g h, p (g*h) ≤ p g+p h
  inv : ∀ g, p g⁻¹ = p g
  seed : ∀ g ∈ S, p g ≤ 1

def Price (S : Set (Spin E)) (b : ℝ) (g : Spin E) :=
  ∀ p, Toll S p → p g ≤ b

omit [FiniteDimensional ℝ E] in
lemma Price.mul (hu : Price S b u) (hv : Price S C v) :
    Price S (b+C) (u*v) :=
  fun _ hp => (hp.mul _ _).trans (add_le_add (hu _ hp) (hv _ hp))

omit [FiniteDimensional ℝ E] in
lemma Price.inv (hu : Price S b u) : Price S b u⁻¹ :=
  fun _ hp => (hp.inv _).trans_le (hu _ hp)

omit [FiniteDimensional ℝ E] in
lemma Price.le (hu : Price S b u) (he : b ≤ C) : Price S C u := fun _ hp => (hu _ hp).trans he

omit [FiniteDimensional ℝ E] in
lemma Price.twist (hu : Price S b u) (hv : Price S b v) :
    Price S (4*b) ⁅u,v⁆ := by
  rw [commutatorElement_def]
  exact (((hu.mul hv).mul hu.inv).mul hv.inv).le (by linarith)

omit [FiniteDimensional ℝ E] in
lemma price_one (S : Set (Spin E)) : Price S 0 1 := fun _ hp => hp.unit.le

omit [FiniteDimensional ℝ E] in
lemma Price.more (hu : Price S b u) {T : Set (Spin E)} (h : S ⊆ T) :
    Price T b u := fun _ hp => hu _ ⟨hp.unit,hp.mul,hp.inv,fun _ hg => hp.seed _ (h hg)⟩

omit [FiniteDimensional ℝ E] in
lemma price_exists (hu : u ∈ Subgroup.closure S) : ∃ b, 0 ≤ b ∧ Price S b u := by
  induction hu using Subgroup.closure_induction with
  | mem _ h => exact ⟨1,zero_le_one,fun _ hp => hp.seed _ h⟩
  | one => exact ⟨0,le_rfl,price_one S⟩
  | mul _ _ _ _ ix iy =>
    obtain ⟨b,hb,hx⟩ := ix
    obtain ⟨c,hc,hy⟩ := iy
    exact ⟨b+c,add_nonneg hb hc,hx.mul hy⟩
  | inv _ _ ih =>
    obtain ⟨b,hb,hx⟩ := ih
    exact ⟨b,hb,hx.inv⟩

def Net (H : Subgroup (Spin E)) (S : Set (Spin E)) (b δ : ℝ) :=
  ∀ x ∈ H, ∃ y ∈ H, Price S b y ∧ dist y x ≤ δ

end SimilarityDimension
