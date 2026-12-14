import CommutingGraph.Observation
import CommutingGraph.Realize

/-! The exact joint closure, and the first derivative under continuous separating observations. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset Filter
open scoped Classical BigOperators commutatorElement Topology

def edgeTest : Test where
  V := Bool
  decV := inferInstance
  finV := inferInstance
  E := {(true,false)}
  he := Finset.singleton_nonempty _
  hs := by simp [Simple]
  hc := by intro i;cases i <;> simp [adj]

instance : Nonempty Test := ⟨edgeTest⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X] {φ : Profile → X}

theorem observed_closure (hc : Continuous φ) :
    _root_.closure (φ '' actual) = insert (φ 0) (φ '' models) := by
  apply Set.Subset.antisymm (observed_closure_upper hc)
  apply Set.insert_subset
  · refine mem_closure_of_tendsto (hc.continuousAt.tendsto.comp vanishing) ?_
    exact Eventually.of_forall fun k => ⟨_,⟨vanish k,rfl⟩,rfl⟩
  rintro _ ⟨_,⟨A,m,n,hm,hn,rfl⟩,rfl⟩
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero n := ⟨hn.ne'⟩
  refine mem_closure_of_tendsto (hc.continuousAt.tendsto.comp (realization A m n)) ?_
  exact Eventually.of_forall fun k => ⟨_,⟨realize A m n k,rfl⟩,rfl⟩

def Separates (φ : Profile → X) :=
  ∀ w z : Profile, (∀ T, w T < z T) → φ w ≠ φ z

theorem observed_derived (hc : Continuous φ) (hs : Separates φ) :
    derivedSet (φ '' actual) = insert (φ 0) (φ '' proper) := by
  apply Set.Subset.antisymm (observed_upper hc)
  apply Set.insert_subset
  · rw [puncture]
    refine mem_closure_of_tendsto (hc.continuousAt.tendsto.comp vanishing) ?_
    exact Eventually.of_forall fun k =>
      ⟨⟨_,⟨vanish k,rfl⟩,rfl⟩,(hs 0 _ (vanish k).positive).symm⟩
  rintro _ ⟨_,⟨A,m,n,hm,hn,hp,rfl⟩,rfl⟩
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero n := ⟨hn.ne'⟩
  rw [puncture]
  refine mem_closure_of_tendsto (hc.continuousAt.tendsto.comp (realization A m n)) ?_
  exact Eventually.of_forall fun k =>
    ⟨⟨_,⟨realize A m n k,rfl⟩,rfl⟩,(hs _ _ (realization_strict A hp k)).symm⟩

theorem profile_closure : _root_.closure actual = insert 0 models := by
  simpa using observed_closure (continuous_id (X:=Profile))

theorem profile_derived : derivedSet actual = insert 0 proper := by
  have hs : Separates id := fun _ _ h he => (h edgeTest).ne (congrFun he _)
  simpa using observed_derived continuous_id hs

def spectrum (T : Test) := (fun w : Profile => w T) '' actual

theorem spectrum_closure (T : Test) :
    _root_.closure (spectrum T) = insert 0 ((fun w : Profile => w T) '' models) :=
  observed_closure (continuous_apply T)

theorem spectrum_derived (T : Test) :
    derivedSet (spectrum T) = insert 0 ((fun w : Profile => w T) '' proper) :=
  observed_derived (continuous_apply T) (fun _ _ h => (h T).ne)

end CommutingGraph
