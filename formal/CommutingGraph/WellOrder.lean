import CommutingGraph.Classification
import Mathlib.Topology.Order.Monotone
import Mathlib.Order.WellFoundedSet

/-! The reverse order is a well-order, including on the closure. -/
noncomputable section
namespace CommutingGraph
open Subgroup Finset Filter
open scoped Classical BigOperators commutatorElement Topology

lemma unit_bounds (T : Test) : _root_.closure (spectrum T) ⊆ Set.Icc 0 1 := by
  apply closure_minimal _ isClosed_Icc
  rintro _ ⟨_,⟨A,rfl⟩,rfl⟩
  exact ⟨(A.positive _).le,A.bounded _⟩

lemma left_gap (T : Test) {x : ℝ} (hx : x ∈ _root_.closure (spectrum T)) :
    ∃ δ > 0, ∀ y ∈ _root_.closure (spectrum T), y < x → δ ≤ x-y := by
  by_cases hz : x = 0
  · subst x
    exact ⟨1,by norm_num,fun _ hy ht => (ht.not_ge (unit_bounds T hy).1).elim⟩
  obtain ⟨a,b,ha,hb,rfl⟩ := scalar_rational T hx hz
  let δ := gapSize b (elementary (2*b)) T.v T.e
  have hd : 0 < δ := gapSize_pos hb (elementary_pos (by positivity)) T.v_pos
  have hc : _root_.closure (spectrum T) ⊆ Set.Iic (a / (b:ℝ) - δ) ∪ Set.Ici (a / (b:ℝ)) := by
    apply closure_minimal _ (isClosed_Iic.union isClosed_Ici)
    rintro _ ⟨_,⟨A,rfl⟩,rfl⟩
    rcases le_or_gt (a / (b:ℝ)) (A.profile T) with he|he
    · exact Or.inr he
    have hu : δ ≤ a / (b:ℝ) - A.profile T :=
      below (H:=A.G) T.he T.hs T.hc ha hb he
    exact Or.inl (le_sub_comm.mp hu)
  exact ⟨δ,hd,fun _ hy ht => le_sub_comm.mp ((hc hy).resolve_right ht.not_ge)⟩

theorem ordered (T : Test) {C : Set ℝ} (hc : C ⊆ _root_.closure (spectrum T)) :
    C.WellFoundedOn (· > ·) := by
  unfold Set.WellFoundedOn
  rw [WellFounded.wellFounded_iff_has_min]
  intro s hs
  let D := Subtype.val '' s
  have hd : D ⊆ _root_.closure (spectrum T) := by
    rintro _ ⟨b,_,rfl⟩;exact hc b.property
  have he : D.Nonempty := hs.image _
  have hu : BddAbove D := ⟨1,fun _ hy => (unit_bounds T (hd hy)).2⟩
  have hp := closure_minimal hd isClosed_closure (csSup_mem_closure he hu)
  obtain ⟨δ,hδ,hg⟩ := left_gap T hp
  have hm : sSup D ∈ D := by
    by_contra hn
    have ho : sSup D ≤ sSup D - δ := by
      refine csSup_le he fun y hy => le_sub_comm.mp (hg y (hd hy) ?_)
      exact lt_of_le_of_ne (le_csSup hu hy) (by rintro rfl;contradiction)
    linarith
  obtain ⟨a,ha,ha'⟩ := hm
  refine ⟨a,ha,fun b hb => not_lt_of_ge ?_⟩
  change (b:ℝ) ≤ (a:ℝ)
  rw [ha']
  exact le_csSup hu (Set.mem_image_of_mem _ hb)

theorem spectrum_ordered (T : Test) : (spectrum T).WellFoundedOn (· > ·) :=
  ordered _ subset_closure

theorem closure_ordered (T : Test) : (_root_.closure (spectrum T)).WellFoundedOn (· > ·) :=
  ordered _ (Set.Subset.refl _)

end CommutingGraph
