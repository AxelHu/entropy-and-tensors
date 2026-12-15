import ToleranceTrees.Collapse

/-! Edge functions with local potentials; links retain only the old labels. -/
noncomputable section
namespace TolerancePairs
open Finset ToleranceTrees
open scoped Classical

variable {V : Type*} [DecidableEq V]

def Edge (K : Family V) (u v : V) := ({u,v} : Finset V) ∈ K

lemma flip {K : Family V} {u v : V} (he : Edge K u v) : Edge K v u := by
  rwa [Edge,pair_comm]

def Grad (W : Finset V) (f : V → V → ℤ) :=
  ∃ g : V → ℤ, ∀ i ∈ W, ∀ j ∈ W, f i j = g j - g i

def Flat (K : Family V) (W : Finset V) (f : V → V → ℤ) :=
  ∀ S ∈ K, S ⊆ W → Grad S f

def link (K : Family V) (x : V) := K.biUnion fun S =>
  if x ∈ S then {S.erase x, S} else ∅

variable {K : Family V} {x : V} {W S : Finset V} {f : V → V → ℤ}

@[simp] lemma mem_link : S ∈ link K x ↔ insert x S ∈ K := by
  rw [link,mem_biUnion]
  constructor
  · rintro ⟨T,hT,h⟩
    split at h
    next hx =>
      rcases mem_insert.mp h with rfl|h
      · rwa [insert_erase hx]
      rw [mem_singleton.mp h,insert_eq_of_mem hx]
      exact hT
    simp at h
  intro h
  refine ⟨_,h,?_⟩
  rw [if_pos (mem_insert_self _ _)]
  by_cases hx : x ∈ S
  · exact mem_insert_of_mem (mem_singleton.mpr (insert_eq_of_mem hx).symm)
  exact mem_insert.mpr (.inl (erase_insert hx).symm)

lemma closed_link (hk : Closed K) : Closed (link K x) := by
  intro S T h ht
  rw [mem_link] at ht ⊢
  exact hk (insert_subset_insert _ h) ht

def Agree (K : Family V) (x : V) (W : Finset V) (f w : V → V → ℤ) :=
  ∀ i ∈ W, ∀ j ∈ W, ({x,i,j} : Finset V) ∈ K → f i j = w i j

def Exact (J : Family V) (B : Finset V) :=
  ∀ W ⊆ B, ∀ w : V → V → ℤ, Flat J W w →
    ∃ g : V → ℤ, ∀ i ∈ W, ∀ j ∈ W, Edge J i j → w i j = g j - g i

lemma triangle (h : Flat K W f) {i j p : V} (hi : i ∈ W) (hj : j ∈ W)
    (hp : p ∈ W) (ht : ({p,i,j} : Finset V) ∈ K) :
    f i j = f p j - f p i := by
  obtain ⟨g,hg⟩ := h _ ht (insert_subset hp (insert_subset hi (singleton_subset_iff.mpr hj)))
  have e := hg i (by simp) j (by simp)
  have e' := hg p (by simp) j (by simp)
  have e'' := hg p (by simp) i (by simp)
  omega

end TolerancePairs
