import CommutingGraph.Branches

/-! Every finite derivative is given by counting prime factors with multiplicity. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset Filter
open scoped Classical BigOperators commutatorElement Topology

variable {X : Type*} [TopologicalSpace X] [T2Space X] {φ : Profile → X}

theorem next_layer (h : Probe φ) (k : ℕ) :
    derivedSet (φ '' layer k) = φ '' layer (k+1) := by
  apply Set.Subset.antisymm
  · intro x hx
    by_cases hz : x = φ 0
    · exact ⟨0,Set.mem_insert _ _,hz.symm⟩
    obtain ⟨m,n,ha,he⟩ := branch_point h hx hz
    rw [branch_derived h ha] at he
    obtain ⟨_,⟨A,a,b,h₁,h₂,h₃,rfl⟩,he⟩ := he.resolve_left hz
    refine ⟨A.law (m*a) (n*b),Or.inr ⟨A,m*a,n*b,?_,rfl⟩,?_⟩
    · exact ⟨Nat.mul_pos ha.1 h₁,Nat.mul_pos ha.2.1 h₂,
        (Nat.add_le_add ha.2.2 (height_pos h₃)).trans_eq
          (height_mul ha.1 ha.2.1 h₁ h₂).symm⟩
    simpa only [Function.comp_apply,FG.law,scale_mul] using he
  rintro _ ⟨w,hw,rfl⟩
  rcases hw with rfl|⟨A,a,b,ha,rfl⟩
  · obtain ⟨m,n,hm⟩ := allowed_exists k
    apply derivedSet_mono _ _ (branch_le φ hm)
    rw [branch_derived h hm]
    exact Set.mem_insert _ _
  obtain ⟨m,n,r,s,hm,hr,hs,hp,rfl,rfl⟩ := peel_prime ha
  apply derivedSet_mono _ _ (branch_le φ hm)
  rw [branch_derived h hm]
  exact Or.inr ⟨A.law r s,⟨A,r,s,hr,hs,hp,rfl⟩,congrArg φ (scale_mul m n r s A.profile)⟩

omit [T2Space X] in
theorem terminal_layer (h : Probe φ) : (⋂ k, φ '' layer k) = {φ 0} := by
  ext x
  rw [Set.mem_iInter,Set.mem_singleton_iff]
  constructor
  · intro hx
    by_contra hz
    obtain ⟨D,hD⟩ := localize h (hx 0) hz
    let F (n : ℕ) := n.primeFactorsList.length
    let S := Finset.range (D+1)
    obtain ⟨w,hw,he⟩ := hx (S.sup F + 1)
    rcases hw with rfl|⟨A,m,n,ha,rfl⟩
    · exact hz he.symm
    have hi := hD.self_of_nhds.2 A m n ha.1 ha.2.1 he
    have hb : height m n ≤ S.sup F := Finset.le_sup (f:=F)
      (show m*n ∈ S from Finset.mem_range.mpr (by omega))
    exact (Nat.not_succ_le_self _) (ha.2.2.trans hb)
  rintro rfl k
  exact ⟨_,Set.mem_insert _ _,rfl⟩

theorem profile_step (k : ℕ) : derivedSet (layer k) = layer (k+1) := by
  simpa using next_layer id_probe k

theorem profile_last : (⋂ k, layer k) = {0} := by
  simpa using terminal_layer id_probe

def scalarLayer (T : Test) (k : ℕ) := (fun w : Profile => w T) '' layer k

theorem scalar_step (T : Test) (k : ℕ) :
    derivedSet (scalarLayer T k) = scalarLayer T (k+1) := next_layer (test_probe T) _

theorem scalar_last (T : Test) : (⋂ k, scalarLayer T k) = {0} := terminal_layer (test_probe T)

end CommutingGraph
