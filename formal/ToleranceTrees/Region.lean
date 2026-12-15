import ToleranceTrees.Collapse

/-! Restrict faces to an interval while requiring specified bags to have too many misses. -/
noncomputable section
namespace ToleranceTrees
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V]

def reject (t : ℕ) (P : Family V) (S : Finset V) := ∀ y ∈ P, t < #(S \ y)

def region (t : ℕ) (P : Family V) (L U : Finset V) :=
  U.powerset.filter fun S => L ⊆ S ∧ reject t P S

variable {P : Family V} {S L U y : Finset V} {t d : ℕ} {v : V}

@[simp] lemma mem_region :
    S ∈ region t P L U ↔ (L ⊆ S ∧ S ⊆ U) ∧ reject t P S := by
  simp only [region,mem_filter,mem_powerset]
  tauto

@[simp] lemma reject_insert :
    reject t (insert y P) S ↔ t < #(S \ y) ∧ reject t P S := by simp [reject]

lemma reject.mono (h : reject t P L) (h' : L ⊆ S) : reject t P S :=
  fun y hy => (h y hy).trans_le (card_le_card (sdiff_subset_sdiff h' Subset.rfl))

lemma clear (hy : t < #(L \ y)) :
    region t (insert y P) L U = region t P L U := by
  ext S
  simp only [mem_region,reject_insert]
  exact ⟨fun e => ⟨e.1,e.2.2⟩,fun e => ⟨e.1,
    hy.trans_le (card_le_card (sdiff_subset_sdiff e.1.1 Subset.rfl)),e.2⟩⟩

lemma finish (h : #L ≤ d) : Piece d (region t ∅ L U) := by
  apply Piece.interval (b:=U) h
  intro S
  simp [reject]

lemma dead (h : #(U \ y) ≤ t) : Piece d (region t (insert y P) L U) := by
  have e : region t (insert y P) L U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro S hs
    obtain ⟨⟨_,hu⟩,he⟩ := mem_region.mp hs
    exact (he y (mem_insert_self _ _)).not_ge
      ((card_le_card (sdiff_subset_sdiff hu Subset.rfl)).trans h)
  rw [e]
  exact .empty

lemma branch (h₁ : Piece d (region t P (insert v L) U))
    (h₂ : Piece d (region t P L (U.erase v))) :
    Piece d (region t P L U) := by
  have he : region t P L U = region t P (insert v L) U ∪ region t P L (U.erase v) := by
    ext S
    simp only [mem_region,mem_union,insert_subset_iff,subset_erase]
    by_cases h : v ∈ S <;> simp [h]
  rw [he]
  apply h₁.join h₂
  intro s hs u hu h
  have hv := (mem_region.mp hs).1.1 (mem_insert_self v L)
  exact (mem_erase.mp ((mem_region.mp hu).1.2 (h hv))).1 rfl

end ToleranceTrees
