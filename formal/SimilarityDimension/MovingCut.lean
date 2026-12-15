import SimilarityDimension.Surcharge

/-! One refinement controlling both disagreement and the price of every close pair. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

open Real MeasureTheory

variable {Ω K I : Type*} [Fintype Ω] [Fintype I]

open AffineOverlap

def tileWidth (I : Type*) [Fintype I] := Fintype.card (I × Fin (2*4+1) → Bool)

variable (k : Ω → Ω) (X : Ω → I → ℝ)

def FourFits (X : Ω → I → ℝ) (k : Ω → K) :=
  ∀ x y, k x = k y → ∀ i, 4 * |X x i-X y i| ≤ 1

structure Cuts (q : ℕ) (k k' : Ω → Ω) : Prop where
  ref : ∀ x y, k' x = k' y → k x = k y
  arity : ∀ x, ((cell k x).image k').card ≤ q

lemma makes_cut (a : ℝ) : Cuts (tileWidth I) k (nextKey X k 4 a) := by
  let g := digits (tests X k 4) a
  let z := finer k g
  refine ⟨fun x y e => (Prod.mk.inj ((representative_eq z _ _).mp e)).1, fun x => ?_⟩
  have h (w : Ω) : z (representative z w) = z w :=
    Classical.choose_spec (show ∃ y, z y = z w from ⟨w,rfl⟩)
  refine card_le_card_of_injOn g (t:=univ) (fun _ _ => mem_univ _) ?_
  intro u hu v hv e
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
  have he : k a = k b := (mem_cell.mp ha).trans (mem_cell.mp hb).symm
  have hh : g a = g b := ((Prod.mk.inj (h a)).2.symm.trans e).trans (Prod.mk.inj (h b)).2
  exact (representative_eq z a b).mpr (Prod.ext he hh)

omit [Fintype Ω] in
lemma hit_cut (a : ℝ) {x y : Ω} (he : k x = k y)
    (hd : nextKey X k 4 a x ≠ nextKey X k 4 a y) :
    ∃ i, 0 < |X x i-X y i| ∧ premium |X x i-X y i| ≤ invoice k X a x y := by
  have hn : digits (tests X k 4) a x ≠ digits (tests X k 4) a y :=
    fun e => hd ((representative_eq (finer k (digits (tests X k 4) a)) _ _).mpr (Prod.ext he e))
  obtain ⟨l,hl⟩ := Function.ne_iff.mp hn
  change decide (tests X k 4 l x ≤ a) ≠ decide (tests X k 4 l y ≤ a) at hl
  refine ⟨l.1,abs_pos.mpr (sub_ne_zero.mpr ?_),?_⟩
  · intro h
    simp only [tests,tile,h,(representative_eq k x y).mpr he] at hl
    exact hl rfl
  refine le_trans ?_ (single_le_sum (f:=fun s => separationFee X k x y s a)
    (fun _ _ => mul_nonneg (zero_le_one.trans (premium_ge _)) (mark_nn _)) (mem_univ l))
  dsimp only
  rw [separationFee,cutHit,mark_true hl,mul_one]

structure MovingStep (μ : Law Ω) (w : Ω → ℝ) (k k' : Ω → Ω) (X : Ω → I → ℝ)
    extends Cuts (tileWidth I) k k' where
  fits : FourFits X k'
  charge : Ω → Ω → ℝ
  nn : ∀ x y, 0 ≤ charge x y
  cap : (within μ k).avg charge ≤ cutPrice I
  cheap : (within μ k).avg charge ≤ cutPrice I * mean μ w
  hit : ∀ x y, k x = k y → k' x ≠ k' y → ∃ i, 0 < |X x i-X y i| ∧
    premium |X x i-X y i| ≤ charge x y

theorem moving_cut (μ : Law Ω) (h : Fits X k) {w : Ω → ℝ}
    (hw : ∀ x, 0 ≤ w x) (ht : Ticket k X w) :
    ∃ k' : Ω → Ω, Nonempty (MovingStep μ w k k' X) := by
  obtain ⟨a,ha,hp⟩ := (invoice_paid μ k X h).shift
  refine ⟨nextKey X k 4 a,⟨⟨makes_cut k X a,?_,invoice k X a,invoice_nn _ _ _,
    hp.trans (prediction_cap μ k X h), hp.trans (prediction_bound μ k X ht hw),
    fun _ _ => hit_cut k X a⟩⟩⟩
  intro x y e i
  simpa using tile_detect X k 4 h ha e i

end SimilarityDimension
