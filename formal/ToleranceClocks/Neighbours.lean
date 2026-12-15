import ToleranceClocks.Clock

/-! A direct colourful principle with a hereditary test family, without using homology. -/
noncomputable section
namespace ToleranceClocks
open Finset ToleranceTrees
open scoped Classical

variable {V : Type} [DecidableEq V] {K M : Family V} {d : ℕ}

def Local (M K : Family V) (d : ℕ) :=
  ∀ S ∈ M, #S ≤ d+1 → S ∈ K

def Augment (M : Family V) :=
  ∀ S ∈ M, ∀ T ∈ M, #S < #T → ∃ i ∈ T, i ∉ S ∧ insert i S ∈ M

def Pocket (M K : Family V) (d : ℕ) :=
  ∃ B ∈ M, #B ≤ d ∧ ∃ T ∈ K, B ⊆ T ∧ ∀ x, insert x B ∈ M → x ∈ T

omit [DecidableEq V] in
lemma test_all (hk : Presented K d) (hc : Closed M) (h : Local M K d) : M ⊆ K := by
  obtain ⟨c,hh⟩ := hk
  intro S hs
  have hl := h _ (hc (c.locate (S:=S) rfl).1 hs) (hh.cost _)
  exact hh.stable _ hl _ (c.base (S:=S) rfl).symm

theorem neighbours (hk : Presented K d) (hc : Closed M) (hne : M.Nonempty)
    (h : Local M K d) : Pocket M K d := by
  have ha := test_all hk hc h
  obtain ⟨c,hh⟩ := hk
  obtain ⟨S,hs,hm⟩ := exists_max_image _ c.score hne
  obtain ⟨hl,hu⟩ := c.locate (S:=S) rfl
  have ht := hl.trans hu
  refine ⟨_,hc hl hs,hh.cheap _ (ha hs),_,hh.stable _ (ha hs) _
    ((c.read _ _).mpr ⟨ht,Subset.rfl⟩),ht,?_⟩
  intro x hx
  have eq := le_antisymm (hm _ hx) (((c.base (S:=S) rfl).symm.le).trans
    (c.mono (show c.lo (c.score S) ⊆ insert x _ from subset_insert _ _)))
  exact ((c.read _ _).mp eq).2 (mem_insert_self _ _)

theorem matroid (hk : Presented K d) (hc : Closed M) (hne : M.Nonempty)
    (hm : Augment M) (h : Local M K d) :
    ∃ T ∈ K, ∀ U ∈ M, Disjoint U T → #U ≤ d := by
  obtain ⟨B,hB,hb,T,ht,_,he⟩ := neighbours hk hc hne h
  refine ⟨T,ht,?_⟩
  intro U hu hd
  by_contra! h'
  obtain ⟨x,hx,_,hh⟩ := hm _ hB _ hu (hb.trans_lt h')
  exact disjoint_left.mp hd hx (he x hh)

#print axioms neighbours
#print axioms matroid

end ToleranceClocks
