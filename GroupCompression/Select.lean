import GroupCompression.Average

/-! A group version of the Moshkovitz--Zhu conditioned-fiber step. -/
noncomputable section
namespace GroupCompression
open Subgroup
open scoped commutatorElement
variable {G : Type*} [Group G] [Finite G]

lemma fiber_select (G : Type*) [Group G] [Finite G] :
    ∃ x : G, breadth x + 4 * avg (fun y : clan x => breadth y.val) ≤
      -5 * Real.log (commProb G : ℝ) := by
  let m := -5 * Real.log (commProb G : ℝ)
  let F := fun p : Pairs G => breadth p.val.1 + 4 * breadth p.val.2
  have hF : avg F ≤ m := by
    have e : avg (fun p : Pairs G => breadth p.val.2) = avg (fun p : Pairs G => breadth p.val.1) :=
      avg_equiv (swapPairs G) (fun p => breadth p.val.1)
    rw [show F = (fun p : Pairs G => breadth p.val.1 + 4 * breadth p.val.2) from rfl,
      avg_add,avg_mul,e]
    unfold m
    linarith [log_cp G]
  letI := Fintype.ofFinite G
  letI := Fintype.ofFinite (Pairs G)
  letI (x : G) := Fintype.ofFinite (clan x)
  let Gf := fun q : (Σ x : G, clan x) => breadth q.1 + 4 * breadth q.2.val
  have ed : ∑ p : Pairs G, F p = ∑ q, Gf q :=
    Fintype.sum_equiv (splitPairs G) _ _ (fun _ => rfl)
  have eg : ∑ _ : Pairs G, m = ∑ _ : (Σ x : G, clan x), m :=
    Fintype.sum_equiv (splitPairs G) _ _ (fun _ => rfl)
  by_contra! he
  have u : ∑ _ : Pairs G, m < ∑ p, F p := by
    rw [ed,eg,Fintype.sum_sigma,Fintype.sum_sigma]
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro x _
    have a : avg (fun _ : clan x => m) < avg (fun y : clan x => breadth x + 4 * breadth y.val) := by
      rw [avg_const,avg_add,avg_const,avg_mul]
      exact he x
    rw [avg_def,avg_def,div_lt_div_iff_of_pos_right (pos _)] at a
    exact a
  have v := div_lt_div_of_pos_right u (pos (Pairs G))
  rw [← avg_def,← avg_def,avg_const] at v
  exact v.not_ge hF

theorem first_bound (G : Type*) [Group G] [Finite G] [Group.IsNilpotent G] :
    ∃ H : Subgroup G, len G - len H + len (commutator H) ≤
      -5 * Real.log (commProb G : ℝ) := by
  obtain ⟨x,hx⟩ := fiber_select G
  obtain ⟨C,_,hC⟩ := cheap_derived (clan x)
  have hd := avg_le (restrict_breadth (clan x))
  refine ⟨C.map (clan x).subtype,?_⟩
  have h1 : len (commutator (C.map (clan x).subtype)) = len (commutator C) := by
    rw [← len_map _ (C.map (clan x).subtype).subtype_injective,
      ← len_map (commutator C) C.subtype_injective,map_subtype_commutator,map_subtype_commutator,
      ← map_commutator, len_map _ (clan x).subtype_injective]
  rw [h1,len_map _ (clan x).subtype_injective]
  rw [breadth] at hx
  linarith

end GroupCompression
