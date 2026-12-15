import LerayColours.Channel
import LerayColours.Mayer

/-! A cover by initial subfamilies. An intersection of r pieces pays r−1 in cochain degree. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

variable {P Q R : Family V} {f g : Co V k} {n m d : ℕ} {a : Arrow V k}

def cover (R : Family V) (F : V → Family V) (I : Finset V) : Family V :=
  {s | s ∈ R ∧ ∃ i ∈ I, s ∈ F i}

def overlap (R : Family V) (F : V → Family V) (T : Finset V) : Family V :=
  {s | s ∈ R ∧ ∀ i ∈ T, s ∈ F i}

theorem Van.cover_lemma (I : Finset V) (F : V → Family V) (hR : Middle R)
    (hF : ∀ i, Lower (F i))
    (h : ∀ T ⊆ I, T.Nonempty → ∀ m, m + #T = n+1 → Van a (overlap R F T) m) :
    Van a (cover R F I) n := by
  induction I using Finset.induction_on generalizing R n with
  | empty =>
    rw [show cover R F ∅ = ∅ by ext; simp [cover]]
    exact Van.zero _ _
  | @insert x I hx ih =>
    have hp : Initial (R ∩ F x) R :=
      ⟨fun _ he => he.1,fun _ _ e hs ht => ⟨hs,hF _ e ht.2⟩⟩
    have hq : Initial (cover R F I) R := by
      refine ⟨fun _ he => he.1,?_⟩
      rintro _ _ e hs ⟨_,y,hy,ht⟩
      exact ⟨hs,y,hy,hF _ e ht⟩
    have hv := h {x} (singleton_subset_iff.mpr (mem_insert_self _ _))
      (singleton_nonempty _) n (by simp)
    rw [show overlap R F {x} = R ∩ F x by ext; simp [overlap]] at hv
    have hw := ih hR (fun T ht => h T (ht.trans (subset_insert _ _)))
    have he : cover R F (insert x I) = (R ∩ F x) ∪ cover R F I := by
      ext; simp [cover]
    rw [he]
    apply Van.union hR hp hq hv hw
    intro m hm
    rw [show (R ∩ F x) ∩ cover R F I = cover (R ∩ F x) F I by ext; simp [cover]; tauto]
    apply ih (hR.initial hp)
    intro T ht hh u hu
    have hs := h (insert x T) (insert_subset_insert x ht)
      (insert_nonempty _ _) u (by rw [card_insert_of_notMem (mt (@ht x) hx)]; omega)
    rw [show overlap R F (insert x T) = overlap (R ∩ F x) F T by
      ext; simp [overlap,and_assoc]] at hs
    exact hs

#print axioms Van.cover_lemma

end LerayColours
