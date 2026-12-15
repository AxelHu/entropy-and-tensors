import SimilarityDimension.Sole

/-! Invariance, nested cylinder covers, and support of the coding law. -/

noncomputable section
namespace SimilarityDimension
open Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension

variable {A E : Type*} [Fintype A] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m n : ℕ}

namespace SIFS
variable (D : SIFS A E)

open Module
variable [FiniteDimensional ℝ E]

open Metric MeasureTheory Filter Topology
variable [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma F_mem {X : Set E} (h : ∀ a, Set.MapsTo (D.letter a) X X)
    (w : W A n) {x : E} (hx : x ∈ X) : D.F w x ∈ X := by
  rw [F,B,L,O,←D.act]
  generalize List.ofFn w = u
  induction u with
  | nil => exact hx
  | cons a u ih => exact h a ih

lemma supported {X : Set E} (hc : IsClosed X) (hn : X.Nonempty)
    (h : ∀ a, Set.MapsTo (D.letter a) X X) :
    ∀ᵐ x ∂D.measure, x ∈ X := by
  obtain ⟨x,hx⟩ := hn
  letI : MeasurableSpace A := ⊤
  letI : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
  rw [measure,ae_map_iff (p:=fun x => x ∈ X) D.code_meas.aemeasurable hc.measurableSet]
  exact Eventually.of_forall fun ω => hc.mem_of_tendsto (D.act_limit x ω)
    (Eventually.of_forall fun _ => D.F_mem h _ hx)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma cylinder_cover {X : Set E} (h : X ⊆ ⋃ a, D.letter a '' X) (n : ℕ) :
    X ⊆ ⋃ w : W A n, D.F w '' X := by
  induction n with
  | zero =>
    intro x hx
    exact Set.mem_iUnion.mpr ⟨Fin.elim0,x,hx,by simp [F,L,B,O,rat,trn,rot,one_apply]⟩
  | succ n ih =>
    intro x hx
    obtain ⟨a,y,hy,rfl⟩ := Set.mem_iUnion.mp (h hx)
    obtain ⟨v,z,hz,rfl⟩ := Set.mem_iUnion.mp (ih hy)
    exact Set.mem_iUnion.mpr ⟨prepend a v,z,hz,D.actWord_lead _ _ _⟩


end SIFS

end SimilarityDimension
