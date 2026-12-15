import LerayColours.One

/-! One deletion from a prescribed set. Bound by the restricted quadratic maximum. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

variable {P Q R : Family V} {f g : Co V k} {n m d : ℕ} {a : Arrow V k}

variable {D : Finset V}

def allowed (P : Family V) (D : Finset V) : Family V :=
  {s | s ∈ P ∨ ∃ i ∈ D, s.erase i ∈ P}

lemma Lower.allowed (h : Lower P) (D : Finset V) : Lower (allowed P D) := by
  intro s t e ht
  rcases ht with ht|⟨i,hi,he⟩
  · exact .inl (h e ht)
  exact .inr ⟨i,hi,h (erase_subset_erase _ e) he⟩

lemma relative_allowed (P : Family V) (D X : Finset V) :
    (allowed P D ∩ box X) \ (P ∩ box X) =
    cover (Pᶜ ∩ box X) (deletable P) (D ∩ X) := by
  ext s
  constructor
  · rintro ⟨⟨hs,hx⟩,hn⟩
    have he : s ∉ P := fun e => hn ⟨e,hx⟩
    obtain ⟨i,hi,h⟩ := hs.resolve_left he
    have hh : i ∈ s := by
      by_contra hh
      exact he (by rwa [erase_eq_of_notMem hh] at h)
    exact ⟨⟨he,hx⟩,i,mem_inter.mpr ⟨hi,hx hh⟩,h⟩
  rintro ⟨⟨hs,hx⟩,i,hi,h⟩
  exact ⟨⟨.inr ⟨i,(mem_inter.mp hi).1,h⟩,hx⟩,fun e => hs e.1⟩

theorem restricted [Fintype V] (h : Lower P) (hr : Regular k P d) (hd : d ≤ m)
    (hm : ∀ r : ℕ, 1 ≤ r → r ≤ #D → r*(d+3) ≤ m+1+r*r) :
    Regular k (allowed P D) m := by
  intro X a n hn
  have hi : Initial (P ∩ box X) (allowed P D ∩ box X) :=
    ⟨fun _ hs => ⟨.inl hs.1,hs.2⟩,fun _ _ e hs ht => ⟨h e ht.1,hs.2⟩⟩
  apply Van.glue ((h.allowed D).middle.inter (Lower.box X).middle) hi (hr _ a n (hd.trans_lt hn))
  rw [relative_allowed]
  apply Van.cover_lemma (D ∩ X) _ (h.dual.slice X) h.deletable
  intro T ht he u hu
  have hv := hm (#T) (card_pos.mpr he) (card_le_card (ht.trans inter_subset_left))
  rw [show #T*(d+3) = #T*(d+2)+#T by ring] at hv
  exact marked_van h hr (ht.trans inter_subset_right) he (by omega) a

theorem one_label (h : Lower P) (hr : Regular k P d) (i : V) :
    Regular k (allowed P {i}) d := by
  intro X
  by_cases hi : i ∈ X
  · apply Toggle.bound ((h.allowed {i}).middle.inter (Lower.box X).middle) (x:=i)
    intro s
    have hs : insert i s ∈ P → s.erase i ∈ P :=
      fun e => h ((erase_subset i s).trans (subset_insert _ _)) e
    have ht : s ∈ P → s.erase i ∈ P := h (erase_subset _ _)
    simp [allowed,insert_subset_iff,hi,or_iff_right_of_imp hs,or_iff_right_of_imp ht]
  have he : allowed P {i} ∩ box X = P ∩ box X := by
    ext s
    by_cases hs : s ⊆ X
    · simp [allowed,erase_eq_of_notMem (mt (@hs i) hi)]
    simp [hs]
  rw [he]
  exact hr X

#print axioms restricted
#print axioms one_label

end LerayColours
