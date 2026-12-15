import ToleranceClocks.Critical
import Mathlib.Data.Nat.Lattice

/-! The Erdős–Gallai number as a genuine finite extremum. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {V α : Type} [DecidableEq V] {I : Finset α} {E : α → Finset V} {t r : ℕ}

lemma support_bound (h : ∀ i ∈ I, #(E i) ≤ r) : #(I.biUnion E) ≤ #I*r :=
  card_biUnion_le.trans (by simpa using
    (I.sum_le_card_nsmul (fun i => #(E i)) r h))

def budget (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 => r*budget r t + 1

lemma tight_bound (h : Tight t I E) (he : ∀ i ∈ I, #(E i) ≤ r) :
    #I ≤ budget r t := by
  induction t generalizing I with
  | zero =>
    apply card_le_one.mpr
    intro i hi j hj
    by_contra e
    obtain ⟨D,hd⟩ := h i hi
    obtain ⟨x,_,hx⟩ := hd.2.2 _ hj (Ne.symm e)
    have := card_pos.mpr (show D.Nonempty from ⟨x,hx⟩)
    exact (not_lt_of_ge hd.1) this
  | succ t ih =>
    rcases eq_empty_or_nonempty I with rfl|⟨a,ha⟩
    · simp
    let F (x : V) := I.filter fun i => ∃ D, Witness (t+1) I E i D ∧ x ∈ D
    have hF (x : V) : Tight t (F x) E := by
      intro i hi
      obtain ⟨_,D,hw,hx⟩ := mem_filter.mp hi
      refine ⟨D.erase x,?_,hw.2.1.mono_left (erase_subset _ _),?_⟩
      · rw [card_erase_of_mem hx]
        have := hw.1
        omega
      intro j hj e
      obtain ⟨hj',D',hw',hx'⟩ := mem_filter.mp hj
      obtain ⟨y,hy,hy'⟩ := hw.2.2 _ hj' e
      exact ⟨y,hy,mem_erase.mpr ⟨fun t => disjoint_left.mp hw'.2.1 hx' (t ▸ hy),hy'⟩⟩
    have hs : I ⊆ insert a ((E a).biUnion F) := by
      intro i hi
      by_cases e : i = a
      · exact mem_insert.mpr (.inl e)
      obtain ⟨D,hw⟩ := h i hi
      obtain ⟨x,hx,hx'⟩ := hw.2.2 _ ha (Ne.symm e)
      exact mem_insert_of_mem (mem_biUnion.mpr
        ⟨x,hx,mem_filter.mpr ⟨hi,D,hw,hx'⟩⟩)
    have ht : #((E a).biUnion F) ≤ #(E a)*budget r t :=
      support_bound fun x _ => ih (hF x) (fun i hi => he _ (mem_filter.mp hi).1)
    exact ((card_le_card hs).trans (card_insert_le _ _)).trans
      (Nat.add_le_add_right (ht.trans (Nat.mul_le_mul_right _ (he a ha))) 1)

def sizes (r t : ℕ) : Set ℕ := {n | ∃ (α V : Type) (_ : DecidableEq V)
  (I : Finset α) (E : α → Finset V),
  Critical t I E ∧ (∀ i ∈ I, #(E i) = r) ∧ n = #(I.biUnion E)}

def eta (r k : ℕ) := sSup (sizes r (k-1))

lemma bounded (r t : ℕ) : BddAbove (sizes r t) := by
  refine ⟨budget r t * r,?_⟩
  rintro _ ⟨α,V,_,I,E,h,he,rfl⟩
  have hl (i) (hi : i ∈ I) := (he i hi).le
  exact (support_bound hl).trans (Nat.mul_le_mul_right _ (tight_bound h.1 hl))

lemma support_le (h : Critical t I E) (he : ∀ i ∈ I, #(E i) = r) :
    #(I.biUnion E) ≤ eta r (t+1) := by
  apply le_csSup (bounded r t)
  exact ⟨α,V,_,I,E,h,he,rfl⟩

end ToleranceClocks
