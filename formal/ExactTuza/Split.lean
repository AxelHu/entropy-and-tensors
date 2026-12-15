import ExactTuza.System

/-! The conditional set-pair sum after a Bernoulli split is at most one, for each possible split. -/
noncomputable section
namespace ExactTuza
open Finset ExtremeBalls
open scoped Classical

namespace Sys
variable {ι V : Type} [DecidableEq V] {a b m L : ℕ} {s : Sys ι V a b}
  {i j : ι} {x y : V} {R T : Finset V}

def live (s : Sys ι V a b) (R : Finset V) := s.I.filter fun i => s.Q i ⊆ R

lemma Z_live (hn : (s.live R).Nonempty) :
    s.Z R = ∑ i ∈ s.live R, mass #(s.B i ∩ R) #(s.Q i) := by
  obtain ⟨i,hi⟩ := hn
  obtain ⟨hi,hs⟩ := mem_filter.mp hi
  rw [Z,live,sum_filter]
  refine sum_congr rfl fun j hj => ?_
  rw [value]
  by_cases h : s.Q j ⊆ R
  · rw [if_pos h,if_pos h]
  have hd : ¬ Disjoint (s.B j) R := by
    obtain ⟨x,hx,hy⟩ := cross_at hj hi (by intro e; subst j; exact h hs)
    exact fun hd => disjoint_left.mp hd hx (hs hy)
  rw [if_neg h,if_neg h,if_neg hd]

lemma Z_live_le (hn : (s.live R).Nonempty) : s.Z R ≤ 1 := by
  rw [Z_live hn]
  refine bollobas (X:=s.space) (P:=fun i => s.B i ∩ R) (Q:=s.Q) ⟨?_,?_⟩ ?_ ?_
  · exact fun i hi => (disj (mem_filter.mp hi).1).mono_left inter_subset_left
  · intro i hi j hj he
    obtain ⟨x,hx,hy⟩ := cross_at (mem_filter.mp hi).1 (mem_filter.mp hj).1 he
    exact ⟨x,mem_inter.mpr ⟨hx,(mem_filter.mp hj).2 hy⟩,hy⟩
  · exact fun i hi => inter_subset_left.trans (subset_union_left.trans (inside (mem_filter.mp hi).1))
  exact fun i hi => subset_union_right.trans (inside (mem_filter.mp hi).1)

lemma Z_le (s : Sys ι V a b) (R : Finset V) : s.Z R ≤ 1 := by
  by_cases h : (s.live R).Nonempty
  · exact Z_live_le h
  let J := s.I.filter fun i => Disjoint (s.B i) R
  have he : s.Z R = ∑ i ∈ J, mass #(s.B i) #(s.Q i \ R) := by
    unfold Z J
    rw [sum_filter]
    refine sum_congr rfl fun i hi => ?_
    rw [value,if_neg (fun hn => h ⟨_,mem_filter.mpr ⟨hi,hn⟩⟩)]
  rw [he]
  refine bollobas (X:=s.space) (P:=s.B) (Q:=fun i => s.Q i \ R) ⟨?_,?_⟩ ?_ ?_
  · exact fun i hi => (disj (mem_filter.mp hi).1).mono_right sdiff_subset
  · intro i hi j hj e
    obtain ⟨x,hx,hy⟩ := cross_at (mem_filter.mp hi).1 (mem_filter.mp hj).1 e
    exact ⟨x,hx,mem_sdiff.mpr ⟨hy,disjoint_left.mp (mem_filter.mp hi).2 hx⟩⟩
  · exact fun i hi => subset_union_left.trans (inside (mem_filter.mp hi).1)
  exact fun i hi => sdiff_subset.trans (subset_union_right.trans (inside (mem_filter.mp hi).1))

end Sys

end ExactTuza
