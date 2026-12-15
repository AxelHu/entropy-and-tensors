import LerayColours.Marked
import LerayColours.Nerve
import LerayColours.Parabola

/-! One deletion in an arbitrary Leray complex. No collapsibility or representability hypothesis. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

variable {P Q R : Family V} {f g : Co V k} {n m d : ℕ} {a : Arrow V k}

/-- A set becomes a face by deleting at most one of its labels. -/
def one (P : Family V) : Family V := {s | s ∈ P ∨ ∃ i ∈ s, s.erase i ∈ P}

def deletable (P : Family V) (i : V) : Family V := {s | s.erase i ∈ P}

lemma Lower.deletable (h : Lower P) (i : V) : Lower (deletable P i) :=
  fun _ _ e x => h (erase_subset_erase _ e) x

lemma Lower.one (h : Lower P) : Lower (one P) := by
  intro s t e ht
  rcases ht with ht|⟨i,_,hi⟩
  · exact .inl (h e ht)
  have hh := h (erase_subset_erase i e) hi
  by_cases he : i ∈ s
  · exact .inr ⟨i,he,hh⟩
  exact .inl (by rwa [erase_eq_of_notMem he] at hh)

lemma complement_eq (P : Family V) (X : Finset V) :
    (one P ∩ box X) \ (P ∩ box X) = cover (Pᶜ ∩ box X) (deletable P) X := by
  ext s
  constructor
  · rintro ⟨⟨hs,hx⟩,hn⟩
    have he : s ∉ P := fun e => hn ⟨e,hx⟩
    obtain ⟨i,hi,h⟩ := hs.resolve_left he
    exact ⟨⟨he,hx⟩,i,hx hi,h⟩
  rintro ⟨⟨hs,hx⟩,i,_,hi⟩
  have he : s.erase i ∈ P := hi
  have hh : i ∈ s := by
    by_contra e
    rw [erase_eq_of_notMem e] at he
    exact hs he
  exact ⟨⟨.inr ⟨i,hh,he⟩,hx⟩,fun h => hs h.1⟩

theorem leray_one [Fintype V] (h : Lower P) (hr : Regular k P d) :
    Lower (one P) ∧ Regular k (one P) (limit d) := by
  refine ⟨h.one,?_⟩
  intro X a n hn
  have hi : Initial (P ∩ box X) (one P ∩ box X) :=
    ⟨fun _ hs => ⟨.inl hs.1,hs.2⟩,fun _ _ e hs ht => ⟨h e ht.1,hs.2⟩⟩
  apply Van.glue (h.one.middle.inter (Lower.box X).middle) hi (hr _ a n ((limit_le d).trans_lt hn))
  rw [complement_eq]
  apply Van.cover_lemma X _ (h.dual.slice X) h.deletable
  intro T ht he m hm
  exact marked_van h hr ht he (threshold hn hm) a

#print axioms leray_one

end LerayColours
