import CriticalSlices.Siblings
import CriticalSlices.MassCriterion

/-! The projected mass bound works even when the allowed digits depend
on the whole prefix. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset
open scoped Classical
open PadicOverlap PadicOverlap.Law DiagonalOverlap DiagonalDimension
universe u
variable {A B C : Type u} [Fintype A] [Fintype B] [Fintype C]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

namespace Tower
open Metric MeasureTheory
variable {D : SIFS A E} {d b : ℝ} (s : Tower D ⊥ d) {V : Space E}

lemma branches (hv : D.Stable V) (hc : ∀ i, (s.p i).Slim V b)
    (i : ℕ) (U : Set s.Path) (x : s.Path) (hx : x ∈ U)
    (hp : ∀ y ∈ U, ∀ w ∈ U, ∀ j < i, y j = w j)
    (ht : ∀ y ∈ U, ∀ w ∈ U, dist (shadow V (s.code y)) (shadow V (s.code w)) ≤ s.time.r (i+1)) :
    ((univ.filter fun a : s.alph i => ∃ y ∈ U, y i = a).card:ℝ) ≤
      Real.exp (b*s.time.step i) := by
  rw [←s.eq]
  apply (hc i).1 (x i)
  intro a ha
  obtain ⟨y,hy,rfl⟩ := (mem_filter.mp ha).2
  exact s.one_shade hv hc y x (hp y hy x hx) (ht y hy x hx)

end Tower
end FixedSlices
