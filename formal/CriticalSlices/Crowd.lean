import CriticalSlices.Stratum

/-! Multiplicity on unit balls gives a uniform estimate on larger balls. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset MeasureTheory Metric
open scoped Classical RealInnerProductSpace
variable {B : Type*} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

def Crowd (E : Type*) [NormedAddCommGroup E] (R C : ℝ) :=
  ∀ {B : Type*} (f : B → E) (s : Finset B) (z : E) (M : ℝ), 0 ≤ M →
    (∀ x ∈ s, ‖f x - z‖ ≤ R) →
    (∀ t ⊆ s, (∀ x ∈ t, ∀ y ∈ t, ‖f x - f y‖ ≤ 1) → (t.card : ℝ) ≤ M) →
      (s.card:ℝ) ≤ C*M

universe v
theorem crowd (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ Crowd.{_,v} E R C := by
  obtain ⟨s,hs,h⟩ := totallyBounded_iff.mp (isCompact_closedBall (0:E) R).totallyBounded
    (1/2) (by norm_num)
  let g := hs.toFinset
  refine ⟨(g.card:ℝ)+1,by simp,?_⟩
  intro B f b z M hM hp hh
  let t (y : E) := b.filter fun x => f x-z ∈ ball y (1/2)
  have hc : b ⊆ g.biUnion t := by
    intro x hx
    obtain ⟨y,hy⟩ := Set.mem_iUnion.mp (h (show f x-z ∈ closedBall (0:E) R by
      simpa using hp x hx))
    obtain ⟨hy',he⟩ := Set.mem_iUnion.mp hy
    exact mem_biUnion.mpr ⟨y,hs.mem_toFinset.mpr hy',mem_filter.mpr ⟨hx,he⟩⟩
  have ht (y) : ((t y).card:ℝ) ≤ M := by
    refine hh _ (filter_subset _ _) ?_
    intro a ha b hb
    have h₁ := mem_ball.mp (mem_filter.mp ha).2
    have h₂ := mem_ball.mp (mem_filter.mp hb).2
    have hj := (dist_triangle_right _ _ y).trans (add_le_add h₁.le h₂.le)
    rw [dist_eq_norm,sub_sub_sub_cancel_right,show (1:ℝ)/2+1/2=1 by norm_num] at hj
    exact hj
  have hm : (b.card:ℝ) ≤ ∑ y ∈ g, ((t y).card:ℝ) := by
    exact_mod_cast (card_le_card hc).trans card_biUnion_le
  apply hm.trans
  apply (sum_le_sum (fun y _ => ht y)).trans
  rw [sum_const,nsmul_eq_mul]
  gcongr
  simp

end FixedSlices
