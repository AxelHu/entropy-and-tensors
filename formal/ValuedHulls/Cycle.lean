import ValuedHulls.Slots
import Mathlib.Data.Finset.Max

/-! In a directed graph with an outgoing edge everywhere, an inclusion-minimal
nonempty set with the same property induces a permutation, with no extra edges. -/
noncomputable section
namespace ValuedHulls
open Finset Fintype
open scoped BigOperators Classical

variable {B : Type*} [Fintype B] [Nonempty B]

theorem cycle (R : B → B → Prop) (hr : ∀ i, ∃ j, R i j) :
    ∃ S : Finset B, S.Nonempty ∧ ∃ π : Equiv.Perm B,
      (∀ i ∉ S, π i = i) ∧ ∀ i ∈ S, (π i ∈ S ∧ R i (π i)) ∧
        ∀ j ∈ S, R i j → π i = j := by
  let U := univ.filter fun S : Finset B => S.Nonempty ∧ ∀ i ∈ S, ∃ j ∈ S, R i j
  have hu : U.Nonempty := ⟨univ,mem_filter.mpr ⟨mem_univ _,univ_nonempty,
    fun i _ => by obtain ⟨j,hj⟩ := hr i; exact ⟨j,mem_univ _,hj⟩⟩⟩
  obtain ⟨S,hS,hmin⟩ := exists_min_image U Finset.card hu
  obtain ⟨hs,h⟩ := (mem_filter.mp hS).2
  have tight (f : B → B) (hf : ∀ i ∈ S, f i ∈ S ∧ R i (f i)) :
      S.image f = S := by
    have ss : S.image f ⊆ S := image_subset_iff.mpr fun i hi => (hf i hi).1
    apply eq_of_subset_of_card_le ss
    refine hmin _ (mem_filter.mpr ⟨mem_univ _,image_nonempty.mpr hs,?_⟩)
    exact fun i hi => ⟨f i,mem_image_of_mem _ (ss hi),(hf i (ss hi)).2⟩
  choose! k hk hR using h
  let f := fun i => if i ∈ S then k i else i
  have hf (i : B) (h : i ∈ S) : f i ∈ S ∧ R i (f i) := by
    simpa [f,h] using And.intro (hk i h) (hR i h)
  have hsur : Function.Surjective f := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨j,_,hj⟩ := mem_image.mp ((tight f hf).symm ▸ hi : i ∈ S.image f)
      exact ⟨j,hj⟩
    exact ⟨i,by simp [f,hi]⟩
  have hinj := Finite.injective_iff_surjective.mpr hsur
  refine ⟨S,hs,Equiv.ofBijective f ⟨hinj,hsur⟩,
    fun i hi => show f i = i from if_neg hi,fun i hi => ⟨hf i hi,?_⟩⟩
  intro j hj he
  let g := Function.update f i j
  have hg : ∀ l ∈ S, g l ∈ S ∧ R l (g l) := by
    intro l hl
    by_cases el : l = i
    · subst l
      simpa [g] using And.intro hj he
    simpa [g,el] using hf l hl
  have he' : f i ∈ S.image g := by rw [tight g hg]; exact (hf i hi).1
  obtain ⟨l,_,hl⟩ := mem_image.mp he'
  by_cases hli : l = i
  · subst l
    exact show f i = j from (by simpa [g] using hl.symm)
  exact (hli (hinj (by simpa [g,hli] using hl))).elim

end ValuedHulls
