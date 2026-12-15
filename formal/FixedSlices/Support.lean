import FixedSlices.FiniteTarget
import SimilaritySlices.UpperSet

/-! Support and the geometric upper bound on the price of the zero space. -/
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
variable {D : SIFS A E} {d : ℝ} {X : Set E}

omit [FiniteDimensional ℝ E] in
lemma word_maps (h : ∀ a, Set.MapsTo (D.letter a) X X) (w : List A) :
    Set.MapsTo (fun z => w.foldr D.letter z) X X := by
  intro z hz
  induction w with
  | nil => exact hz
  | cons a w ih => exact h a ih

omit [FiniteDimensional ℝ E] in
lemma Block.maps (h : ∀ a, Set.MapsTo (D.letter a) X X) (p : Block A B)
    (hp : p.RealCode) (x : B) : Set.MapsTo ((p.sys D hp).letter x) X X := by
  intro z hz
  rw [p.sys_letter]
  exact word_maps h (p.word x) hz

lemma Plan.cap (hf : D.Full) (hk : IsCompact X) (hn : X.Nonempty)
    (h : ∀ a, Set.MapsTo (D.letter a) X X) (hd : 0 ≤ d)
    (he : dimH X ≤ ENNReal.ofReal d) (i : Plan D d) : i.sys.dim ≤ d := by
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  have hh := i.sys.supported hk.isClosed hn (i.p.maps h i.hp)
  have hx : i.sys.measure X ≠ 0 := by
    intro hz
    have hy : ∀ᵐ x ∂i.sys.measure, x ∉ X := by simpa [ae_iff] using hz
    obtain ⟨x,hx,hnx⟩ := (hh.and hy).exists
    exact hnx hx
  have hm := (i.sys.coding_dimension (i.p.full_reflect D i.hp i.mark hf)).2.2.1 X hx
  exact (ENNReal.ofReal_le_ofReal_iff hd).mp (hm.trans he)

end FixedSlices
