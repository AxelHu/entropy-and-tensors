import BilinearExplosion.Depth

noncomputable section
namespace BilinearExplosion
open Finset Function Module
open scoped Classical

variable {K V X : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup X] [Module K X] {ι : Type} {n s m l v r q j N b c d : ℕ}

variable {T : Type} [AddCommGroup T] [Fintype T] {f : T → K}

def live (f : T → K) := univ.filter (fun x => f x ≠ 0)

lemma live_step (f : T → K) (u : T) :
    #(live (shift u f - f)) ≤ 2 * #(live f) := by
  let g := fun x : T => x-u
  have h : live (shift u f - f) ⊆ live f ∪ (live f).image g := by
    intro x hx
    apply mem_union.mpr
    by_cases h : f x ≠ 0
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _,h⟩)
    right
    refine mem_image.mpr ⟨x+u, mem_filter.mpr ⟨mem_univ _,?_⟩,add_sub_cancel_right ..⟩
    simpa [live,shift,not_ne_iff.mp h] using hx
  exact (card_le_card h).trans ((card_union_le _ _).trans (by
    rw [two_mul]
    exact Nat.add_le_add_left card_image_le _))

theorem density (h : Depth d f) (hf : ∃ x, f x ≠ 0) :
    Fintype.card T ≤ 2^d * #(live f) := by
  induction d generalizing f with
  | zero =>
    obtain ⟨x,hx⟩ := hf
    rw [Depth] at h
    have he : live f = univ := by ext y; simp [live,h y x,hx]
    simp [he]
  | succ d ih =>
    by_cases he : Depth 0 f
    · obtain ⟨x,hx⟩ := hf
      rw [Depth] at he
      have hh : live f = univ := by ext y; simp [live,he y x,hx]
      rw [hh,card_univ]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    rw [Depth] at he
    rw [Depth] at h
    push Not at he
    obtain ⟨x,y,hxy⟩ := he
    have ht := ih (h (x-y)) ⟨y, by simpa [shift,sub_eq_zero] using hxy⟩
    rw [pow_succ,mul_assoc]
    exact ht.trans (Nat.mul_le_mul_left _ (live_step f _))

end BilinearExplosion
end
