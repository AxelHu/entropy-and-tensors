import ArityCost.Split

/-! Put active slots in the observed block and the others on one
spare color. All but one diagonal in the single scalar test disappear. -/
namespace ArityCost
open Finset Function LocalDecoder
noncomputable section
variable {p a b t L m n M : ℕ}

namespace Scale
variable (h : Scale n m b) [NeZero p]

lemma null_diag (i : Fin n) (S : Finset (Slots m)) (x : Slots m → h.space p)
    (s : Slots m) (hs : s ∉ S) (e : (x s).2 i = 0) : h.diag p i S x = 0 := by
  have k : h.back i S x = 0 := by
    refine sum_eq_zero fun r _ => prod_eq_zero (mem_univ s) ?_
    simp [tooth,hs,e]
  rw [h.factor,k,mul_zero,Int.cast_zero]

lemma isolate (i : Fin n) (S : Finset (Slots m)) (x : Slots m → h.space p)
    (sz : S.card = m) (a : ∀ s ∈ S, (x s).2 = 0)
    (z : ∀ s ∉ S, ∀ j, j ≠ i → (x s).2 j = 0) :
    h.joint p x = grow p (below b m i) (h.diag p i S x) := by
  have eq (j : Fin n) : (∑ T ∈ allSets m, h.diag p j T x) = h.diag p j S x := by
    have mem : S ∈ allSets m := mem_filter.mpr ⟨mem_univ _,sz⟩
    rw [sum_eq_single_of_mem S mem]
    intro T hT e
    have g : ¬ S ⊆ T := fun u => e (eq_of_subset_of_card_le u
      ((mem_filter.mp hT).2.trans sz.symm).le).symm
    obtain ⟨s,hs,ht⟩ := not_subset.mp g
    exact h.null_diag j T x s ht (by rw [a s hs];rfl)
  rw [h.eval_joint]
  simp only [eq]
  rw [sum_eq_single_of_mem i (mem_univ _)]
  intro j _ e
  have v : S.card < (univ : Finset (Slots m)).card := by
    rw [card_univ,Fintype.card_fin,sz]; have := h.pos;omega
  obtain ⟨s,_,hs⟩ := exists_mem_notMem_of_card_lt_card v
  rw [h.null_diag j S x s hs (z s hs j e),map_zero]

end Scale

end
end ArityCost
