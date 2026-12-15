import LerayColours.Marked

/-! The simultaneous link intersection in Selvaraja's Question 6.2. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V W : Type*} [DecidableEq V] [DecidableEq W] {k : Type*} [Field k]
  {K : Family (V ⊕ W)} {d : ℕ} {T : Finset V} {X : Finset W}

namespace Links

def tag : V ↪ V ⊕ W := ⟨Sum.inl,fun _ _ h => Sum.inl.inj h⟩
def free : W ↪ V ⊕ W := ⟨Sum.inr,fun _ _ h => Sum.inr.inj h⟩

def chart (T : Finset V) : Chart W (V ⊕ W) where
  e := free
  B := T.map tag
  apart := by intro v; simp [free,tag]

def common (K : Family (V ⊕ W)) (T : Finset V) : Family W :=
  {s | ∀ i ∈ T, (T.erase i).map tag ∪ s.map free ∈ K}

lemma lower (h : Lower K) (T : Finset V) : Lower (common K T) :=
  fun _ _ e hc i hi => h (union_subset_union Subset.rfl (map_subset_map.mpr e)) (hc i hi)

lemma remove (s : Finset W) (T : Finset V) (i : V) :
    ((chart T).lift s).erase (Sum.inl i) = (T.erase i).map tag ∪ s.map free := by
  change (s.map free ∪ T.map tag).erase (tag i) = _
  rw [erase_union_distrib,map_erase,erase_eq_of_notMem (show tag i ∉ s.map free
    by simp [free,tag]),union_comm]

lemma mark_iff (s : Finset W) (T : Finset V) :
    (chart T).lift s ∈ clears K (T.map tag) ↔ s ∈ common K T := by
  constructor
  · intro h i hi
    rw [← remove]
    exact h _ (mem_map.mpr ⟨i,hi,rfl⟩)
  intro h j hj
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
  rw [show (tag i : V ⊕ W) = Sum.inl i from rfl,remove]
  exact h i hi

lemma marked_eq (h : Lower K) (ht : T.map tag ∉ K) (X : Finset W) :
    marked K (T.map tag) ((chart T).lift X) =
      (chart T).push (common K T ∩ box X) := by
  ext r
  constructor
  · intro hr
    have he : (chart T).lift ((chart T).undo r) = r := by
      ext y
      rcases y with i|j
      · have ht' : Sum.inl i ∈ r ↔ i ∈ T :=
          ⟨fun hi => by simpa [chart,Chart.lift,free,tag] using hr.1.2 hi,fun hi =>
            active hr (mem_map.mpr ⟨i,hi,rfl⟩)⟩
        simpa [Chart.lift,chart,free,tag] using ht'.symm
      simp [Chart.lift,Chart.undo,chart,free,tag]
    have hh := (chart T).sub hr.1.2
    rw [Chart.inverse] at hh
    exact ⟨_,⟨(mark_iff _ _).mp (by rw [he]; exact hr.2),hh⟩,he⟩
  rintro ⟨s,⟨hs,hx⟩,rfl⟩
  exact ⟨⟨fun he => ht (h subset_union_right he),
    union_subset_union (map_subset_map.mpr hx) Subset.rfl⟩,(mark_iff _ _).mpr hs⟩

end Links

end LerayColours
