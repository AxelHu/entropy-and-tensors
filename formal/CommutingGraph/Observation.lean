import CommutingGraph.Ultralimit
import Mathlib.Topology.DerivedSet

/-! Limits under any continuous observation, including individual graph densities. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset Filter
open scoped Classical BigOperators commutatorElement Topology

instance : Nonempty FG := ⟨bundle Unit⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X]

omit [T2Space X] in
lemma puncture {a : X} {S : Set X} :
    a ∈ derivedSet S ↔ a ∈ _root_.closure (S \ {a}) := by
  rw [mem_derivedSet,accPt_principal_iff_clusterPt,mem_closure_iff_clusterPt]

lemma observed_upper {φ : Profile → X} (hc : Continuous φ) :
    derivedSet (φ '' actual) ⊆ insert (φ 0) (φ '' proper) := by
  intro x hx
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_ultrafilter.mp (puncture.mp hx)
  have he : ∀ᶠ i in u, ∃ A : FG, φ A.profile = i ∧ i ≠ x := by
    refine (show ∀ᶠ i in u, i ∈ φ '' actual \ {x} from hu).mono ?_
    rintro i ⟨⟨_,⟨A,rfl⟩,ha⟩,hi⟩
    exact ⟨A,ha,hi⟩
  obtain ⟨A,hA⟩ := pick he
  obtain ⟨w,hw,hs⟩ := joint_limit u A
  have ht : Tendsto (fun i => φ (A i).profile) u (𝓝 x) :=
    (Filter.tendsto_id'.mpr hl).congr' (hA.mono fun _ hi => hi.1.symm)
  have eq : φ w = x := tendsto_nhds_unique (hc.continuousAt.tendsto.comp hw) ht
  rcases hs with rfl | hp | ha
  · rw [←eq];exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨w,hp,eq⟩
  obtain ⟨i,⟨hi,hn⟩,hi'⟩ := (hA.and ha).exists
  exact (hn (hi.symm.trans ((congrArg φ hi').trans eq))).elim

lemma observed_closure_upper {φ : Profile → X} (hc : Continuous φ) :
    _root_.closure (φ '' actual) ⊆ insert (φ 0) (φ '' models) := by
  rw [closure_eq_self_union_derivedSet]
  refine Set.union_subset (Set.Subset.trans (Set.image_mono actual_models)
    (Set.subset_insert _ _)) ?_
  exact (observed_upper hc).trans (Set.insert_subset_insert (Set.image_mono proper_models))

end CommutingGraph
