import CriticalSlices.Reading

/-! Full-space decoding and conditional projected multiplicity. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset MeasureTheory Metric
open scoped Classical RealInnerProductSpace
universe v u
variable {A B : Type u} [Fintype A] [Fintype B] {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
variable {D : SIFS A E} {V S : Submodule ℝ E} {d δ η t R C : ℝ}
variable {X : Set E} {b : ℝ}
namespace Forest
variable (s : Forest D V d b)

variable {F : s.Path → E} (hf : ∀ x n, ∃ y : E, ‖y‖ ≤ (D.radius:ℝ) ∧
    F x = (s.stem x n).foldr D.letter y)
include hf

lemma recover (x y : s.Path) (n : ℕ) (h : dist (F x) (F y) ≤ s.time.r n) :
    ∀ i < n, x i = y i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he := ih (h.trans (s.time.r_anti (Nat.lt_succ_self n)).le)
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hn|rfl
    · exact he _ hn
    by_contra hne
    obtain ⟨u,hu,hx⟩ := hf x (i+1)
    obtain ⟨v,hv,hy⟩ := hf y (i+1)
    rw [hx,hy,stem,stem,s.agree he,List.foldr_append,List.foldr_append,dist_eq_norm,
      norm_word,s.scale,s.time.r_succ] at h
    exact ((s.tree i (s.stem y i)).apart _ _ hne _ _ hu hv).not_ge
      (le_of_mul_le_mul_left h (s.time.r_pos i))

lemma branches (i : ℕ) (U : Set s.Path) (x : s.Path) (hx : x ∈ U)
    (hp : ∀ y ∈ U, ∀ w ∈ U, ∀ j < i, y j = w j)
    (ht : ∀ y ∈ U, ∀ w ∈ U, dist (shadow V (F y)) (shadow V (F w)) ≤ s.time.r (i+1)) :
    ((univ.filter fun a : s.alph i => ∃ y ∈ U, y i = a).card:ℝ) ≤
      Real.exp (b*s.time.step i) := by
  apply (s.tree i (s.stem x i)).thin
  intro a ha b hb
  obtain ⟨y,hy,rfl⟩ := (mem_filter.mp ha).2
  obtain ⟨z,hz,rfl⟩ := (mem_filter.mp hb).2
  obtain ⟨u,hu,hu'⟩ := hf y (i+1)
  obtain ⟨v,hv,hv'⟩ := hf z (i+1)
  have h := ht _ hy _ hz
  rw [hu',hv',stem,stem,s.agree (hp _ hy _ hx),s.agree (hp _ hz _ hx),
    List.foldr_append,List.foldr_append,dist_eq_norm,←map_sub,
    shadow_word,s.scale,s.time.r_succ] at h
  exact ⟨u,v,hu,hv,le_of_mul_le_mul_left h (s.time.r_pos i)⟩

end Forest
end FixedSlices
