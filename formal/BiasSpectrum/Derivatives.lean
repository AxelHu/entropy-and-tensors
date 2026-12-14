import Mathlib.Topology.DerivedSet
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Tactic.Push

/-! Cantor--Bendixson derivatives, in a recursion convenient for both
the local finite refinements and the product lower bound. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

abbrev Rank := Ordinal.{0}
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {C D : Set X} {a b : Rank} {x : X}

def stage (C : Set X) (a : Rank) : Set X :=
  {x | x ∈ C ∧ ∀ b < a, x ∈ derivedSet (stage C b)}
termination_by a

lemma mem_stage : x ∈ stage C a ↔ x ∈ C ∧ ∀ b < a, x ∈ derivedSet (stage C b) := by
  rw [stage]
  rfl

@[simp] lemma stage_zero (C : Set X) : stage C 0 = C := by
  ext; simp [mem_stage]

lemma stage_subset (C : Set X) (a : Rank) : stage C a ⊆ C :=
  fun _ h => (mem_stage.mp h).1

lemma stage_anti (h : b ≤ a) : stage C a ⊆ stage C b :=
  fun _ hx => mem_stage.mpr ⟨(mem_stage.mp hx).1, fun _ h' =>
    (mem_stage.mp hx).2 _ (h'.trans_le h)⟩

lemma stage_succ (hc : IsClosed C) (a : Rank) :
    stage C (Order.succ a) = derivedSet (stage C a) := by
  apply Subset.antisymm
  · exact fun _ hx => (mem_stage.mp hx).2 _ (Order.lt_succ a)
  · intro x hx
    exact mem_stage.mpr ⟨(isClosed_iff_derivedSet_subset C).mp hc
      (derivedSet_mono _ _ (stage_subset C a) hx),
      fun b hb => derivedSet_mono _ _ (stage_anti (Order.lt_succ_iff.mp hb)) hx⟩

lemma stage_closed [T1Space X] (hc : IsClosed C) (a : Rank) : IsClosed (stage C a) := by
  have h : stage C a = C ∩ ⋂ b : Rank, ⋂ (_ : b < a), derivedSet (stage C b) := by
    ext; simp [mem_stage]
  rw [h]
  exact hc.inter (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_derivedSet _)

lemma stage_mono (h : C ⊆ D) (a : Rank) : stage C a ⊆ stage D a := by
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    intro x hx
    exact mem_stage.mpr ⟨h (mem_stage.mp hx).1, fun b hb =>
      derivedSet_mono _ _ (ih b hb) ((mem_stage.mp hx).2 _ hb)⟩

lemma stage_shift {E : Set Y} {f : X → Y} (hf : Continuous f) (hi : Function.Injective f)
    (h : MapsTo f C (stage E a)) (b : Rank) : MapsTo f (stage C b) (stage E (a+b)) := by
  induction b using WellFoundedLT.induction with
  | _ b ih =>
    intro x hx
    have hy := h (stage_subset C b hx)
    refine mem_stage.mpr ⟨stage_subset E a hy, ?_⟩
    intro d hd
    rcases lt_or_ge d a with h'|h'
    · exact (mem_stage.mp hy).2 _ h'
    have he : d-a < b := (Ordinal.sub_lt_of_le h').mpr hd
    have h₁ := hf.image_derivedSet (A:=stage C (d-a)) hi
      (mem_image_of_mem f ((mem_stage.mp hx).2 _ he))
    rw [←Ordinal.add_sub_cancel_of_le h']
    exact derivedSet_mono _ _ (ih _ he).image_subset h₁

lemma stage_image {f : X → Y} (hf : Continuous f) (hi : Function.Injective f) (a : Rank) :
    f '' stage C a ⊆ stage (f '' C) a := by
  have h : MapsTo f C (stage (f '' C) 0) := by
    rw [stage_zero]; exact mapsTo_image f C
  simpa only [zero_add] using (stage_shift hf hi h a).image_subset

lemma stage_neighborhood {O : Set X} (ho : IsOpen O) (h : O ∩ C ⊆ D) (a : Rank) :
    O ∩ stage C a ⊆ stage D a := by
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    rintro x ⟨hx,ha⟩
    refine mem_stage.mpr ⟨h ⟨hx,stage_subset C a ha⟩, ?_⟩
    intro b hb
    apply accPt_iff_nhds.mpr
    intro U hu
    obtain ⟨y,⟨⟨hU,hO⟩,hy⟩,hne⟩ := accPt_iff_nhds.mp
      ((mem_stage.mp ha).2 b hb) _ (inter_mem hu (ho.mem_nhds hx))
    exact ⟨y,⟨hU,ih _ hb ⟨hO,hy⟩⟩,hne⟩

private lemma missing (hc : IsClosed C) (ha : 0 < a) (hx : x ∉ stage C a) :
    ∃ b < a, x ∉ derivedSet (stage C b) := by
  by_contra! he
  exact hx (mem_stage.mpr ⟨(isClosed_iff_derivedSet_subset C).mp hc
    (by simpa only [stage_zero] using he 0 ha),he⟩)

lemma stage_union (hc : IsClosed C) (hd : IsClosed D) (a : Rank) :
    stage (C ∪ D) a = stage C a ∪ stage D a := by
  refine Subset.antisymm ?_ (union_subset (stage_mono subset_union_left a)
    (stage_mono subset_union_right a))
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    intro x hx
    rcases eq_or_ne a 0 with h|h
    · subst a;simpa only [stage_zero] using hx
    have ha : 0 < a := bot_lt_iff_ne_bot.mpr h
    by_contra! hn
    have h₁ : x ∉ stage C a := fun hx => hn (Or.inl hx)
    have h₂ : x ∉ stage D a := fun hx => hn (Or.inr hx)
    obtain ⟨b,hb,he⟩ := missing hc ha h₁
    obtain ⟨c,hc',hf⟩ := missing hd ha h₂
    have h' := max_lt hb hc'
    have hm := (mem_stage.mp hx).2 _ h'
    rw [show stage (C ∪ D) (max b c) = stage C (max b c) ∪ stage D (max b c) from
      Subset.antisymm (ih _ h') (union_subset (stage_mono subset_union_left _)
        (stage_mono subset_union_right _)), derivedSet_union] at hm
    rcases hm with hm|hm
    · exact he (derivedSet_mono _ _ (stage_anti (le_max_left _ _)) hm)
    · exact hf (derivedSet_mono _ _ (stage_anti (le_max_right _ _)) hm)

lemma stage_biUnion {ι : Type*} (A : ι → Set X) (s : Finset ι)
    (hc : ∀ i ∈ s, IsClosed (A i)) (a : Rank) :
    stage (⋃ i ∈ s, A i) a = ⋃ i ∈ s, stage (A i) a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
    exact subset_empty_iff.mp (stage_subset _ _)
  | @insert i s _ ih =>
    have hs : ∀ j ∈ s, IsClosed (A j) := fun j hj => hc j (Finset.mem_insert_of_mem hj)
    simp only [Finset.set_biUnion_insert]
    rw [stage_union (hc i (Finset.mem_insert_self _ _)) (isClosed_biUnion_finset hs), ih hs]

end
end BiasSpectrum
