import ToleranceClocks.Compact
import ToleranceClocks.Depth
import ToleranceClocks.Drop

/-! Every nonface has a uniform positive distance gap on the compact domain. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {V : Type} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Family V}

namespace Model

lemma one_gap (m : Model V E K) (S : Finset V) (hs : S ∉ K) :
    ∃ b : ℝ, 0 < b ∧ ∀ x ∈ m.X, ∃ i ∈ S, b ≤ depth (m.C i) x := by
  obtain ⟨u,hu,_⟩ := m.no S hs 0
  have hn : S.Nonempty := ⟨u,hu⟩
  let f (x : E) := S.sup' hn (fun i => depth (m.C i) x)
  have hc : Continuous f := Continuous.finset_sup'_apply
    (f:=fun i => depth (m.C i)) hn (fun _ _ => depth_cont _)
  obtain ⟨y,_,hy⟩ := m.cp.exists_isMinOn m.ne hc.continuousOn
  refine ⟨f y,?_,?_⟩
  · obtain ⟨i,hi,he⟩ := m.no S hs y
    exact lt_of_lt_of_le (depth_pos (m.finite i) he)
      (le_sup' (fun j => depth (m.C j) y) hi)
  intro x hx
  obtain ⟨i,hi,e⟩ := exists_mem_eq_sup' hn (fun j => depth (m.C j) x)
  exact ⟨i,hi,(show f y ≤ f x from hy hx).trans_eq e⟩

lemma gap [Fintype V] (m : Model V E K) :
    ∃ b : ℝ, 0 < b ∧ ∀ S ∉ K, ∀ x ∈ m.X, ∃ i ∈ S, b < depth (m.C i) x := by
  have ex (S : Finset V) : ∃ b : ℝ, 0 < b ∧
      (S ∉ K → ∀ x ∈ m.X, ∃ i ∈ S, b ≤ depth (m.C i) x) := by
    by_cases hs : S ∈ K
    · exact ⟨1,zero_lt_one,fun e => (e hs).elim⟩
    obtain ⟨b,hb,he⟩ := m.one_gap S hs
    exact ⟨b,hb,fun _ => he⟩
  choose g hg using ex
  obtain ⟨b,hb,h⟩ := Basin.margin univ g (fun S _ => (hg S).1)
  refine ⟨b,hb,?_⟩
  intro S hs x hx
  obtain ⟨i,hi,he⟩ := (hg S).2 hs x hx
  exact ⟨i,hi,(h _ (mem_univ S)).trans_le he⟩

end Model

end ToleranceClocks
