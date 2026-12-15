import ExtremeBalls.Threshold

/-! The universal monotone bound on the number of labels whose deletion can improve a trimmed objective. -/
noncomputable section
namespace ExtremeBalls
open Finset
open scoped Classical

open ToleranceClocks
variable {W : Type} [DecidableEq W] {Γ : Type*} [LinearOrder Γ]
  {S L : Finset W} {k r : ℕ} {g : Finset W → Γ} {u : Γ}

def Small (g : Finset W → Γ) (r : ℕ) :=
  ∀ S, ∃ A ⊆ S, #A ≤ r ∧ g A = g S

def Drops (g : Finset W → Γ) (S L : Finset W) (u : Γ) (k : ℕ) :=
  (∀ D : Finset W, #D ≤ k → u ≤ g (S \ D)) ∧
    ∀ x ∈ L, ∃ D : Finset W, #D ≤ k ∧ g (S.erase x \ D) < u

theorem abstract_upper (hg : Monotone g) (hs : Small g r)
    (h : Drops g S L u k) : #L ≤ eta r (k+1) := by
  rcases eq_empty_or_nonempty L with rfl|⟨z,hz⟩
  · simp
  let I := S.powerset.filter fun A => #A ≤ r ∧ u ≤ g A
  have hh : Unhit I k := by
    intro D hd he
    obtain ⟨A,ha,hr,hg'⟩ := hs (S \ D)
    have hm : A ∈ I := mem_filter.mpr ⟨mem_powerset.mpr (ha.trans sdiff_subset),
      hr,(h.1 D hd).trans_eq hg'.symm⟩
    obtain ⟨x,hx,hx'⟩ := he _ hm
    exact (mem_sdiff.mp (ha hx)).2 hx'
  have hn (A) (ha : A ∈ I) : A.Nonempty := by
    apply nonempty_iff_ne_empty.mpr
    rintro rfl
    obtain ⟨D,_,hd⟩ := h.2 z hz
    exact hd.not_ge ((mem_filter.mp ha).2.2.trans (hg (empty_subset _)))
  obtain ⟨J,hj,hc,hl⟩ := unhit_bound hh hn (fun _ ha => (mem_filter.mp ha).2.1)
  refine le_trans (card_le_card ?_) hl
  intro x hx
  obtain ⟨D,hd,he⟩ := h.2 x hx
  by_contra ht
  apply hc D hd
  intro A ha
  obtain ⟨hA,_,hu⟩ := mem_filter.mp (hj ha)
  by_contra hm
  apply he.not_ge
  refine hu.trans (hg ?_)
  intro y hy
  exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun e =>
    ht (mem_biUnion.mpr ⟨A,ha,e ▸ hy⟩),mem_powerset.mp hA hy⟩,fun h' => hm ⟨y,hy,h'⟩⟩

#print axioms abstract_upper

end ExtremeBalls
