import SecretForcing.Privacy
import SecretForcing.Telescope

/-! # Eight units must be spent in each five-participant block -/
namespace SecretForcing.Amp
open Thirty Site RankGap

lemma sel_sub (i : I) (l : Leg) : Sel i ⊆ V l := by
  intro s h
  obtain rfl : s = sel i := h
  have : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide +kernel
  rcases this with rfl|rfl|rfl <;> simp [V,Sel]

lemma relevant_sub (l : Leg) :
    (↑Last : Set Site) ∪ ((↑(Legs l) : Set Site) ∪ ↑Edges) ⊆ E := by
  rintro s (h|h|h)
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    trivial
  · simp only [Legs,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl <;> trivial
  · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h
    trivial

variable {r : Rank Site} {ε : ℝ}

lemma Access53.unit (a : Access53 r) : r.h D = 1 := by
  simpa using a.hide (show Free53 ∅ from ⟨0,0, by simp⟩)

lemma Access53.authorized (a : Access53 r) (l : Leg) : r.c D (V l) = 0 :=
  r.recover D Set.subset_union_left (a.read (pair_read l))

lemma Access53.first (a : Access53 r) (l : Leg) :
    r.c (V l) ↑Edges + 3 ≤ r.h (V l) := by
  have e := r.telescope a.unit (a.authorized l) ∅ Edges (by
    intro s hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    refine ⟨_,Set.union_subset (sel_sub i l) (sel_sub (i+1) l),?_,a.read (read_edge i)⟩
    simpa using a.hide (hide_edge i))
  simpa [show Edges.card = 3 by decide +kernel] using e

lemma Access53.second (a : Access53 r) (l : Leg) :
    r.c (V l) (↑(Legs l) ∪ (↑Edges : Set Site)) + 2 ≤ r.c (V l) ↑Edges := by
  have e := r.telescope a.unit (a.authorized l) ↑Edges (Legs l) (by
    intro s hs
    simp only [Legs,Finset.mem_insert,Finset.mem_singleton] at hs
    rcases hs with rfl|rfl
    · exact ⟨_, Set.union_subset (sel_sub 0 l) (Set.subset_union_left.trans
        Set.subset_union_left),a.hide (hide_leg l l),a.read (read_leg l)⟩
    · exact ⟨_, Set.union_subset (sel_sub 0 l) (Set.subset_union_right.trans
        Set.subset_union_left),a.hide (hide_leg (flip l) l),a.read (read_leg (flip l))⟩)
  have ht : (Legs l).card = 2 := by clear e; revert l; decide +kernel
  simpa [ht] using e

lemma Access53.third (a : Access53 r) (l : Leg) :
    r.c (V l) E + 3 ≤ r.c (V l) (↑(Legs l) ∪ (↑Edges : Set Site)) := by
  have e := r.telescope a.unit (a.authorized l) (↑(Legs l) ∪ ↑Edges) Last (by
    intro s hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    exact ⟨_,sel_sub i l,a.hide (hide_last i l),a.read (read_last i)⟩)
  rw [show Last.card = 3 by decide +kernel, Nat.cast_ofNat] at e
  exact (add_le_add (r.anti (V l) (relevant_sub l)) le_rfl).trans e

lemma Fit53.total (a : Fit53 r ε) (l : Leg) : r.h (V l) ≤ 5 * (2 + ε) := by
  have hx (y : Leg) : r.h (X y) ≤ 2 + ε := a.cap _
  have hs (j : I) : r.h (Sel j) ≤ 2 + ε := a.cap _
  unfold V
  linarith only [hx l,hx (flip l),hs 0,hs 1,hs 2,r.subadd (X l) (X (flip l)),
    r.subadd (Sel 0) (Sel 1 ∪ Sel 2),r.subadd (Sel 1) (Sel 2),
    r.subadd (X l ∪ X (flip l)) (Sel 0 ∪ (Sel 1 ∪ Sel 2))]

theorem Fit53.paid (a : Fit53 r ε) (l : Leg) : r.c (X l) E ≤ 1 + 5*ε := by
  have h : r.c D (X l ∪ E) = 1 := by
    simpa [X] using a.hide ((old_free _).mpr (role_private l))
  have u : 1 ≤ r.c (X (flip l)) (X l ∪ E) := by
    apply r.unit h
    exact r.recover D (by tauto_set) (a.read (pair_read l))
  have g : r.c (X l ∪ X (flip l)) E ≤ r.c (V l) E :=
    r.left Set.subset_union_left _
  rw [r.chain] at g
  linarith only [u,g,a.total l,a.first l,a.second l,a.third l]

end SecretForcing.Amp
