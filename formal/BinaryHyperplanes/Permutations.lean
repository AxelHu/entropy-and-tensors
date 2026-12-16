import BinaryHyperplanes.Pencil

/-! Only the indicated transposition contributes. -/
open Finset
namespace BinaryHyperplanes
set_option maxHeartbeats 1200000

open Module
variable {W : Type*} [AddCommGroup W] [Module K W]
  [Fintype (Dual K W)]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {w : ι → ι → W}


omit [DecidableEq ι] in
theorem fixed (w : ι → ι → W) {i j : ι} {σ : Equiv.Perm ι}
    (hid : σ i = i ∨ σ j = j) : ∑ c, term w i j σ c = 0 := by
  apply sum_eq_zero
  intro c _
  unfold term
  rcases hid with h|h
  · rcases bit (c (w i i)) with e|e
    · rw [prod_eq_zero (mem_univ i) (by rw [h,e]),mul_zero]
    · rw [e,twice,zero_mul,zero_mul]
  · rcases bit (c (w j j)) with e|e
    · rw [prod_eq_zero (mem_univ j) (by rw [h,e]),mul_zero]
    · rw [e,twice,mul_zero,zero_mul]

omit [Fintype ι] in
private theorem disjoint_pair {σ : Equiv.Perm ι} {i j : ι}
    (neq : σ ≠ Equiv.swap i j) (inv : ∀ k, σ (σ k) = k)
    (d : i ≠ j) (ej : σ j ≠ j) : ∃ l, σ l ≠ l ∧ l ≠ i ∧ l ≠ σ i := by
  by_cases h : σ i = j
  · by_contra! all
    refine neq (Equiv.ext ?_)
    intro k
    by_cases u : k = i
    · subst k
      exact h.trans (Equiv.swap_apply_left i j).symm
    by_cases v : k = j
    · subst k
      rw [Equiv.swap_apply_right,← h,inv]
    rw [Equiv.swap_apply_of_ne_of_ne u v]
    exact not_ne_iff.mp fun q => v ((all k q u).trans h)
  · exact ⟨j,ej,d.symm,Ne.symm h⟩

theorem vanish (symm : ∀ i j, w i j = w j i) (dim : finrank K W = Fintype.card ι + 1)
    {i j : ι} {σ : Equiv.Perm ι} (neq : σ ≠ Equiv.swap i j) (flip : σ⁻¹ = σ) :
    ∑ c, term w i j σ c = 0 := by
  by_cases hid : σ i = i ∨ σ j = j
  · exact fixed w hid
  obtain ⟨hi,hj⟩ := not_or.mp hid
  have inv (k : ι) : σ (σ k) = k := by
    calc σ (σ k) = σ⁻¹ (σ k) := congrArg (fun g : Equiv.Perm ι => g (σ k)) flip.symm
         _ = k := σ.symm_apply_apply k
  by_cases d : i = j
  · subst j
    refine cheap symm dim i i σ (univ.erase i) (fun k => ?_) ?_
    · by_cases h : k = i
      · subst k
        exact Or.inr ⟨by simp [hi],inv i⟩
      · exact Or.inl (by simp [h])
    · have := Finset.card_pos.mpr (show (univ : Finset ι).Nonempty from ⟨i,mem_univ _⟩)
      rw [card_univ] at this
      rw [card_erase_of_mem (mem_univ _),card_univ]
      simp only [insert_eq_of_mem (mem_singleton_self _),card_singleton]
      omega
  obtain ⟨l,hl,e,f⟩ := disjoint_pair neq inv d hj
  let s := (univ.erase i).erase l
  refine cheap symm dim i j σ s (fun k => ?_) ?_
  · by_cases h : k = i
    · subst k
      exact Or.inr ⟨by simp [s,hi,f.symm],inv i⟩
    by_cases g : k = l
    · subst k
      have u : σ l ≠ i := fun q => f (by rw [← q,inv])
      exact Or.inr ⟨by simp [s,hl,u],inv l⟩
    exact Or.inl (by simp [s,h,g])
  · have pos : 0 < #(univ.erase i) :=
      Finset.card_pos.mpr ⟨l,by simp [e]⟩
    have h : #s = Fintype.card ι - 1 - 1 := by
      rw [show s = (univ.erase i).erase l from rfl,card_erase_of_mem (by simp [e]),
        card_erase_of_mem (mem_univ _),card_univ]
    rw [card_erase_of_mem (mem_univ _),card_univ] at pos
    rw [card_pair d]
    omega

theorem reduce (symm : ∀ i j, w i j = w j i) (dim : finrank K W = Fintype.card ι + 1)
    (i j : ι) :
    (∑ c : Dual K W, ((1+c (w i i))*(1+c (w j j))) * (pencil w c).det) =
      ∑ c, term w i j (Equiv.swap i j) c := by
  rw [terms,← add_sum_erase _ _ (mem_univ (Equiv.swap i j))]
  suffices h : (∑ σ ∈ univ.erase (Equiv.swap i j), ∑ c, term w i j σ c) = 0 by
    rw [h,add_zero]
  apply sum_involution (fun σ _ => σ⁻¹)
  · intro σ _
    have h : (∑ c, term w i j σ c) = ∑ c, term w i j σ⁻¹ c :=
      sum_congr rfl (fun c _ => reverse symm i j σ c)
    exact (congrArg (· + _) h).trans (twice _)
  · intro σ hs e he
    exact e (vanish symm dim (mem_erase.mp hs).1 he)
  · intro σ _
    exact inv_inv σ
  · intro σ hs
    have h := (mem_erase.mp hs).1
    exact mem_erase.mpr ⟨fun e => h (by rw [← inv_inv σ,e,Equiv.swap_inv]),mem_univ _⟩

end BinaryHyperplanes
