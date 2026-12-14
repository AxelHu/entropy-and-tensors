import CommutingGraph.Uniform

/-! Freeze the joint finite template, then realize it as a scaled group quotient. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset Filter
open scoped Classical BigOperators commutatorElement Topology

def proper : Set Profile := {w | ∃ (A : FG) (m n : ℕ),
    0 < m ∧ 0 < n ∧ 1 < m*n ∧ A.law m n = w}

lemma actual_models : actual ⊆ models := by
  rintro _ ⟨A,rfl⟩
  exact ⟨A,1,1,by decide,by decide,scale_id _⟩

lemma proper_models : proper ⊆ models := by
  rintro _ ⟨A,m,n,hm,hn,_,rfl⟩
  exact ⟨A,m,n,hm,hn,rfl⟩

lemma quotient_test {H : Type} [Group H] [Fintype H] {J N : Subgroup H}
    (h : stable J N) (hn : N ≤ J) :
    retained J N ∈ proper ∨ retained J N = (bundle H).profile := by
  have hj := idx_pos J
  have hN := (Nat.card_pos (α:=N))
  by_cases hs : 1 < J.index * Nat.card N
  · left
    letI := normalized h hn
    refine ⟨bundle (J ⧸ N.subgroupOf J),J.index,Nat.card N,hj,hN,hs,?_⟩
    ext T
    exact (model_eq h hn T.E).symm
  right
  have hm : J.index = 1 := by
    have := Nat.le_mul_of_pos_right J.index hN
    omega
  have he : N = ⊥ := (Subgroup.card_le_one_iff_eq_bot _).mp (by rw [hm,one_mul] at hs;omega)
  rw [index_eq_one.mp hm,he]
  ext T
  change mass (⊤ : Subgroup H) ⊥ ∅ T.E = density H T.E
  simp [density,mass,weight,valid,inside,holds,size,cells_card]

variable {I : Type*} {u : Ultrafilter I} {A : I → FG} {p s q : ℕ}

def family (p s : ℕ) : Set Profile :=
  ⋃ d ∈ Set.Iic s, ⋃ n ∈ Set.Iic p, templates d n

lemma family_finite (p s : ℕ) : (family p s).Finite :=
  (Set.finite_Iic _).biUnion fun _ _ => (Set.finite_Iic _).biUnion fun _ _ => templates_finite _ _

lemma freeze {K U : ∀ i, Subgroup (A i).G}
    (h : ∀ᶠ i in u, Candidate p s q (K i) (U i)) :
    ∃ w : Profile, ∀ᶠ i in u, retained (core (K i) (U i)) ⁅U i,K i⁆ = w := by
  let value (i : I) := retained (core (K i) (U i)) ⁅U i,K i⁆
  have he : ∀ᶠ i in u, ∃ w ∈ family p s, value i = w := by
    refine h.mono fun i hi => ⟨value i,?_,rfl⟩
    letI := hi.normal
    have hp := (card_le_of_le (commutator_mono hi.within le_rfl)).trans
      ((budget_size (K i)).trans hi.pay)
    exact Set.mem_biUnion hi.idx (Set.mem_biUnion hp
      (retained_finite (core_stable hi.two hi.within) (core_period hi.within)))
  obtain ⟨w,_,hw⟩ := (Ultrafilter.eventually_exists_mem_iff (family_finite p s)
    (P:=fun w i => value i = w)).mp he
  exact ⟨w,hw⟩

end CommutingGraph
