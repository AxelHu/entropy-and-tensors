import CriticalSlices.Balance

/-! Each node of the rotating tree can choose a guard and a large
subfamily with small projected multiplicity in the current frame. -/
noncomputable section
namespace FixedSlices
open SimilarityDimension Module Filter Topology Finset MeasureTheory Metric
open scoped Classical RealInnerProductSpace
universe v u
variable {A B : Type u} [Fintype A] [Fintype B] {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
variable {D : SIFS A E} {V S : Submodule ℝ E} {d δ η t R C : ℝ}

variable {I : Type u} [Fintype I] {b : ℝ}

structure Sprout (D : SIFS A E) (V : Submodule ℝ E) (b t : ℝ) (g : Spin E)
    (I : Type u) [Fintype I] where
  word : I → List A
  ratio : ∀ i, D.rat (word i) = Real.exp (-t)
  apart : ∀ i j, i ≠ j → ∀ z w : E, ‖z‖ ≤ (D.radius:ℝ) → ‖w‖ ≤ (D.radius:ℝ) →
    Real.exp (-t) < ‖(word i).foldr D.letter z - (word j).foldr D.letter w‖
  thin : ∀ a : Finset I, (∀ i ∈ a, ∀ j ∈ a, ∃ z w : E,
    ‖z‖ ≤ (D.radius:ℝ) ∧ ‖w‖ ≤ (D.radius:ℝ) ∧
    ‖shadow (turn V g) ((word i).foldr D.letter z - (word j).foldr D.letter w)‖ ≤
      Real.exp (-t)) → (a.card:ℝ) ≤ Real.exp (b*t)

namespace Menu
variable (l : Menu D V S) (p : Pack D B)

lemma sprout [Nonempty B] (hs : p.Slim S (finrank ℝ S-δ/2))
    (h : η*(2*finrank ℝ S+1) < δ/2) (hc : l.C ≤ Real.exp (η*p.length))
    (he : η ≤ 1) (hi : Fintype.card I ≤ ⌈(Fintype.card B:ℝ)/((finrank ℝ S:ℝ)+1)⌉₊)
    (g : Spin E) (hg : g ∈ D.K) :
    Nonempty (Sprout D V (1-η) (p.length + l.wait) g I) := by
  obtain ⟨u,hu,a,ha,hb⟩ := l.choose p hs h hc g hg
  obtain ⟨v,hv⟩ := l.pad hu
  have hk : Fintype.card I ≤ Fintype.card a := by
    simpa using hi.trans (Nat.ceil_le.mpr ha)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hk
  let e : I ↪ B := f.trans (Function.Embedding.subtype (· ∈ a))
  have hv' : Real.exp (-(p.length+l.wait)) = D.rat u * (p.r*D.rat v) := by
    rw [neg_add,Real.exp_add,hv,Pack.length,neg_neg,Real.exp_log p.pos]
    ring
  have hm := hv'.le.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right p.pos.le (rat_le D v)) (rat_pos D u).le)
  refine ⟨⟨fun i => u ++ (p.word (e i) ++ v),?_,?_,?_⟩⟩
  · intro i
    rw [D.rat_append,D.rat_append,p.ratio,hv']
  · intro i j hn z w hz hw
    rw [List.foldr_append,List.foldr_append,List.foldr_append,List.foldr_append,norm_word]
    apply lt_of_le_of_lt hm
    apply mul_lt_mul_of_pos_left _ (rat_pos D u)
    refine lt_of_le_of_lt (le_mul_of_one_le_right p.pos.le
      (show 1 ≤ (finrank ℝ E:ℝ)+1 from le_add_of_nonneg_left (Nat.cast_nonneg _))) ?_
    exact p.spread (e.injective.ne hn) (bound_word v hz) (bound_word v hw)
  · intro s H
    have hsa : s.map e ⊆ a := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hx
      exact (f i).property
    rw [←card_map (f:=e)]
    apply le_trans _ (Real.exp_monotone (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right l.wait_nonneg) (sub_nonneg.mpr he)))
    refine hb _ hsa ?_
    intro i hi' j hj
    obtain ⟨i,hi₀,rfl⟩ := mem_map.mp hi'
    obtain ⟨j,hj₀,rfl⟩ := mem_map.mp hj
    obtain ⟨z,w,hz,hw,hh⟩ := H i hi₀ j hj₀
    rw [List.foldr_append,List.foldr_append,List.foldr_append,List.foldr_append,
      shadow_word,←turn_mul] at hh
    exact p.shadow_centres _ (bound_word v hz) (bound_word v hw)
      (le_of_mul_le_mul_left (hh.trans hm) (rat_pos D u))

end Menu
end FixedSlices
