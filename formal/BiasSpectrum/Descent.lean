import BiasSpectrum.Derivatives

/-! Finite refinement principle. Centers are the independent laws. The
hypothesis concerns only actual realizations, not their limit points. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

variable {X M : Type*} [TopologicalSpace X] {C D O : Set X} {a b : Rank} {x : X}

lemma stage_stop [T1Space X] (h : stage C a ⊆ {x}) (hab : a < b) :
    stage C b = ∅ := by
  apply subset_empty_iff.mp
  intro y hy
  have hxy : y = x := h (stage_anti hab.le hy)
  obtain ⟨z,⟨_,hz⟩,hne⟩ := (accPt_iff_nhds.mp ((mem_stage.mp hy).2 a hab))
    Set.univ univ_mem
  exact hne ((show z = x from h hz).trans hxy.symm)

lemma local_close (ho : IsOpen O) (hd : IsClosed D) (h : O ∩ C ⊆ D) :
    O ∩ closure C ⊆ D := ho.inter_closure.trans (closure_minimal h hd)

lemma local_upper [T1Space X] (S : M → Set X) (s : Finset M) (w : M → Rank)
    (u : M → X) (ho : IsOpen O) (hx : x ∈ O)
    (h : O ∩ C ⊆ ⋃ m ∈ s, closure (S m))
    (h₁ : ∀ m ∈ s, stage (closure (S m)) (w m) ⊆ {u m})
    (h₂ : ∀ m ∈ s, w m < a) : x ∉ stage (closure C) a := by
  intro hy
  have h' := local_close ho (isClosed_biUnion_finset fun _ _ => isClosed_closure) h
  have he := stage_neighborhood ho h' a ⟨hx,hy⟩
  rw [stage_biUnion (fun m => closure (S m)) s (fun _ _ => isClosed_closure)] at he
  obtain ⟨m,hm,hx⟩ := mem_iUnion₂.mp he
  rw [stage_stop (h₁ m hm) (h₂ m hm)] at hx
  exact hx

def MinimumAt (R : X → X → Prop) (C : Set X) (x : X) :=
  ∀ᶠ y in 𝓝 x, y ∈ C → R x y

structure Atlas (M X : Type*) [TopologicalSpace X] where
  actual : M → Set X
  weight : M → Rank
  center : M → X
  refine : ∀ m : M, ∀ x ∈ closure (actual m), x ≠ center m →
    ∃ (s : Finset M) (O : Set X), IsOpen O ∧ x ∈ O ∧
      O ∩ actual m ⊆ ⋃ i ∈ s, closure (actual i) ∧ ∀ i ∈ s, weight i < weight m

variable [T1Space X]

/-- Transfinite induction gives both the local order theorem and a unique
possible survivor at the weight of a form. -/
theorem Atlas.descent (F : Atlas M X) (R : X → X → Prop)
    (hm : ∀ m, ∀ x ∈ closure (F.actual m), R (F.center m) x) (m : M) :
    (∀ x ∈ closure (F.actual m), x ∈ range F.center ∧ MinimumAt R (closure (F.actual m)) x) ∧
    stage (closure (F.actual m)) (F.weight m) ⊆ {F.center m} := by
  induction m using WellFounded.induction (InvImage.wf F.weight Ordinal.lt_wf) with
  | h m ih =>
    constructor
    · intro x hx
      by_cases he : x = F.center m
      · subst x
        exact ⟨mem_range_self _,Eventually.of_forall (hm m)⟩
      obtain ⟨s,O,ho,hxO,h,hw⟩ := F.refine m x hx he
      have h' := local_close ho (isClosed_biUnion_finset fun _ _ => isClosed_closure) h
      obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp (h' ⟨hxO,hx⟩)
      refine ⟨((ih j (hw _ hj)).1 _ hxj).1,?_⟩
      have hh : ∀ᶠ y in 𝓝 x, ∀ i ∈ s, y ∈ closure (F.actual i) → R x y := by
        refine (eventually_all_finset s).mpr ?_
        intro i hi
        by_cases hxi : x ∈ closure (F.actual i)
        · exact ((ih i (hw _ hi)).1 _ hxi).2
        · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxi] with y hy
          exact fun hn => (hy hn).elim
      filter_upwards [hh,ho.mem_nhds hxO] with y hy hyO
      intro hy'
      obtain ⟨i,hi,hyi⟩ := mem_iUnion₂.mp (h' ⟨hyO,hy'⟩)
      exact hy _ hi hyi
    · intro x hx
      change x = F.center m
      by_contra hn
      obtain ⟨s,O,ho,hxO,h,hw⟩ := F.refine m x (stage_subset _ _ hx) hn
      exact local_upper F.actual s F.weight F.center ho hxO h
        (fun i hi => (ih i (hw _ hi)).2) hw hx

#print axioms Atlas.descent

end
end BiasSpectrum
