import ExteriorSieve.Gate
import Mathlib.Data.Fintype.Perm

noncomputable section
namespace ExteriorSieve
open Finset Function Module
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable {ι : Type} [Fintype ι] {s t : Finset ι} {i : ι}
  {r T : ℕ} {H : ι → Submodule K V}

variable {j : ℕ} {G : Finset ι → Prop}

abbrev Listing (G : Finset ι → Prop) (j : ℕ) :=
  ↥(failures G j) × Equiv.Perm (Fin j)

def listed (u : Listing G j) : Fin j ≃ ↥u.1.val :=
  u.2.trans (equivFinOfCardEq (mem_filter.mp u.1.property).2.1).symm

def listAt (u : Listing G j) : Fin j → ι := fun k => (listed u k).val

lemma listed_image (u : Listing G j) : univ.image (listAt u) = u.1.val := by
  ext i
  rw [mem_image]
  constructor
  · rintro ⟨x,_,rfl⟩
    exact (listed u x).property
  · intro hi
    obtain ⟨x,hx⟩ := (listed u).surjective ⟨i,hi⟩
    exact ⟨x,mem_univ _,congrArg Subtype.val hx⟩

lemma listed_inj (u : Listing G j) : Injective (listAt u) :=
  Subtype.val_injective.comp (listed u).injective

lemma listings_inj : Injective (listAt (G := G) (j := j)) := by
  rintro ⟨s,e⟩ ⟨t,f⟩ h
  have hist : s = t := Subtype.ext (by
    rw [←listed_image (s,e),←listed_image (t,f),h])
  subst t
  congr 1
  apply Equiv.ext
  intro i
  exact (equivFinOfCardEq (mem_filter.mp s.property).2.1).symm.injective
    (Subtype.ext (congrFun h i))

lemma size_list : Nat.card (Listing G j) = (failures G j).card * j.factorial := by
  rw [Nat.card_eq_fintype_card,Fintype.card_prod,Fintype.card_coe,Fintype.card_perm,
    Fintype.card_fin]

lemma pass_list (u : Listing G j)
    (h : Indep univ (H ∘ listAt u)) : Indep u.1.val H := by
  intro t ht f hf hz i hi
  let c := univ.filter fun l => listAt u l ∈ t
  have image : c.image (listAt u) = t := by
    ext a
    rw [mem_image]
    constructor
    · rintro ⟨l,hl,rfl⟩
      exact (mem_filter.mp hl).2
    · intro ha
      have z := ht ha
      rw [←listed_image u] at z
      obtain ⟨l,hl,rfl⟩ := mem_image.mp z
      exact ⟨l,mem_filter.mpr ⟨hl,ha⟩,rfl⟩
  rw [←image,sum_image (listed_inj u).injOn] at hz
  rw [←image] at hi
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
  exact h c (subset_univ _) (f ∘ listAt u) (fun _ hx => hf _ (mem_filter.mp hx).2) hz l hl

lemma list_failure (u : Listing (gate H h T) j) (hj : j < T) :
    ¬Free univ (H ∘ listAt u) h := by
  intro hf
  obtain ⟨e,ng⟩ := (mem_filter.mp u.1.property).2
  exact ng ⟨e.trans_lt hj,pass_list (H := fun i => strip (H i) h) u hf⟩

end ExteriorSieve
end
