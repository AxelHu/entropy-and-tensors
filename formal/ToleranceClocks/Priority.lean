import ToleranceClocks.Selection
import Mathlib.Order.Extension.Linear

/-! Scores are compared by the first differing mark, then by inclusion of the paid labels. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {I J K : Finset ℕ}

def First (I J : Finset ℕ) :=
  ∃ i ∈ I, i ∉ J ∧ ∀ j ∈ J, j ∉ I → i < j

lemma First.asymm (h : First I J) (h' : First J I) : False := by
  obtain ⟨i,hi,hi',hl⟩ := h
  obtain ⟨j,hj,hj',ht⟩ := h'
  exact (hl _ hj hj').not_ge (ht _ hi hi').le

lemma First.trans (h : First I J) (h' : First J K) : First I K := by
  obtain ⟨i,hi,hi',hl⟩ := h
  obtain ⟨j,hj,hj',ht⟩ := h'
  rcases le_or_gt i j with e|e
  · refine ⟨i,hi,fun t => e.not_gt (ht i t hi'),?_⟩
    intro v hv hv'
    by_cases h : v ∈ J
    · exact hl v h hv'
    exact lt_of_le_of_lt e (ht v hv h)
  have hx : j ∈ I := by_contra fun t => e.not_ge (hl j hj t).le
  refine ⟨j,hx,hj',?_⟩
  intro v hv hv'
  by_cases h : v ∈ J
  · exact e.trans (hl v h hv')
  exact ht v hv h

structure Ticket (V : Type) where
  marks : Finset ℕ
  paid : Finset V

variable {V : Type}

instance : PartialOrder (Ticket V) where
  le a b := First a.marks b.marks ∨ a.marks = b.marks ∧ a.paid ⊆ b.paid
  le_refl _ := .inr ⟨rfl,Subset.rfl⟩
  le_trans := by
    intro a b c h h'
    rcases h with h|⟨he,ht⟩ <;> rcases h' with h'|⟨he',ht'⟩
    · exact .inl (h.trans h')
    · exact .inl (he' ▸ h)
    · exact .inl (he.symm ▸ h')
    exact .inr ⟨he.trans he',ht.trans ht'⟩
  le_antisymm := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h h'
    change First i j ∨ i = j ∧ a ⊆ b at h
    change First j i ∨ j = i ∧ b ⊆ a at h'
    rcases h with h|⟨rfl,ha⟩
    · rcases h' with h'|⟨rfl,_⟩
      · exact (h.asymm h').elim
      exact (h.asymm h).elim
    rcases h' with h'|⟨_,hb⟩
    · exact (h'.asymm h').elim
    rw [Subset.antisymm ha hb]

variable [DecidableEq V] {c : Clock V} {t : ℕ} {S T : Finset V}

lemma Winners.priority (h : Winners c t S I) (h' : Winners c t T J)
    (hs : S ⊆ T) (hne : I ≠ J) : First I J := by
  rcases eq_empty_or_nonempty (J \ I) with he|hn
  · obtain ⟨i,hi,hi'⟩ := not_subset.mp (show ¬I ⊆ J from fun e =>
      hne (Subset.antisymm e (sdiff_eq_empty_iff_subset.mp he)))
    exact ⟨i,hi,hi',fun j hj tj => (tj (sdiff_eq_empty_iff_subset.mp he hj)).elim⟩
  obtain ⟨j,hj,hm⟩ := exists_min_image _ id hn
  obtain ⟨hj,hj'⟩ := mem_sdiff.mp hj
  obtain ⟨D,hd,e⟩ := h'.1 _ hj
  obtain ⟨i,hi,hx⟩ := not_cover h.critical hd.1
  have hij : i ≠ j := fun e => hj' (e ▸ hi)
  have hi' : i ∉ J := fun t => missed.mpr hx (hd.2.2 i t hij)
  have hl := lt_of_le_of_ne ((h.1.obstruction hi hs hx).trans_eq e) hij
  exact ⟨i,hi,hi',fun k hk hk' => hl.trans_le (hm _ (mem_sdiff.mpr ⟨hk,hk'⟩))⟩

lemma Winners.unique (h : Winners c t S I) (h' : Winners c t S J) : I = J :=
  by_contra fun e => (h.priority h' Subset.rfl e).asymm (h'.priority h Subset.rfl (Ne.symm e))

end ToleranceClocks
