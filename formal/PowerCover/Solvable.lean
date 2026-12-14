import PowerCover.Relative

/-! Every finite solvable group is a quotient of a finite group with successive power laws. -/
namespace PowerCover
open scoped commutatorElement
universe u
variable {H : Type u} [Group H] [Finite H]

theorem realize {d : ℕ} (h : derivedSeries H (d+1) = ⊥) :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G) (s : List ℕ) (π : G →* H),
      s.length = d ∧ Laws s G ∧ Function.Surjective π ∧ Quiet π := by
  classical
  let D := derivedSeries H d
  let f := QuotientGroup.mk' D
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective _
  have e : derivedSeries (H ⧸ D) d = ⊥ := by
    rw [← map_derivedSeries_eq hf d,Subgroup.map_eq_bot_iff]
    simp [f,D]
  have q : Quiet f := by
    intro x y hx hy
    have hx' : x ∈ D := (QuotientGroup.eq_one_iff _).mp hx
    have hy' : y ∈ D := (QuotientGroup.eq_one_iff _).mp hy
    have t : ⁅x, y⁆ ∈ derivedSeries H (d+1) := Subgroup.commutator_mem_commutator hx' hy'
    rw [h,Subgroup.mem_bot] at t
    exact commutatorElement_eq_one_iff_commute.mp t
  obtain ⟨G,_,_,s,π,len,ok,onto,u⟩ := relative e f hf q
  refine ⟨G,inferInstance,inferInstance,s,π,len,ok,onto,?_⟩
  intro x y hx hy
  exact u _ _ ((congrArg f hx).trans f.map_one) ((congrArg f hy).trans f.map_one)

theorem covered_iff : Covered H ↔ IsSolvable H := by
  constructor
  · rintro ⟨G,_,_,s,π,h,hπ⟩
    haveI := solvable h
    exact solvable_of_surjective hπ
  · rintro ⟨d,h⟩
    have e : derivedSeries H (d+1) = ⊥ :=
      le_bot_iff.mp ((derivedSeries_antitone H (Nat.le_succ d)).trans h.le)
    obtain ⟨G,_,_,s,π,_,l,q,_⟩ := realize e
    exact ⟨G, inferInstance, inferInstance, s, π, l, q⟩

theorem cover {d : ℕ} (h : derivedSeries H (d+1) = ⊥) :
    ∃ (G : Type u) (_ : Group G) (_ : Finite G) (π : G →* H),
      Function.Surjective π ∧ Quiet π ∧ derivedSeries G (d+1) = ⊥ ∧
      ∀ (ι : Type) [Finite ι] (U : Subgroup (ι → G)), Trivial U := by
  obtain ⟨G,_,_,s,π,hs,l,q,qk⟩ := realize h
  exact ⟨G,inferInstance,inferInstance,π,q,qk,hs ▸ depth l,fun ι _ U => hereditary l ι U⟩

end PowerCover
