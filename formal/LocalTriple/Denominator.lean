import LocalTriple.Model

/-! # Denominator of the symmetric group family -/
namespace LocalTriple.Model
open Equiv Subgroup
variable (n : ℕ) [NeZero n]

lemma size_A : Nat.card (A n) = 6 := by
  rw [A,size_inside,Set.ncard_insert_of_notMem,Set.ncard_insert_of_notMem,Set.ncard_singleton]
  · decide
  · simp [b,c]
  · simp [a,b,c]

lemma size_B : Nat.card (B n) = (n+1).factorial := by
  rw [B,size_inside,Set.ncard_compl,Set.ncard_singleton,Nat.card_sum,zcard,zcard]
  congr 1; omega

omit [NeZero n] in
lemma B_fixes {f : S n} (h : f ∈ B n) : f (a n) = a n :=
  mem_inside.mp h _ (by simp)

omit [NeZero n] in
lemma CD : Nat.card (C n ⊓ D n : Subgroup (S n)) = 1 := by
  rw [Subgroup.card_eq_one,eq_bot_iff]
  rintro _ ⟨⟨x,rfl⟩,hd⟩
  have e₁ : (Sum.inl (x.toAdd.1+0) : Ω n) ∈ ({a n,c n} : Set (Ω n)) :=
    (mem_preserve.mp hd (a n)).mpr (by simp)
  have e₂ : (Sum.inr (x.toAdd.2+0) : Ω n) ∈ ({a n,c n} : Set (Ω n)) :=
    (mem_preserve.mp hd (c n)).mpr (by simp)
  have e : x = 1 := Multiplicative.toAdd.injective
    (Prod.ext (by simpa [a,c] using e₁) (by simpa [a,c] using e₂))
  rw [e,map_one]; exact Subgroup.one_mem _

omit [NeZero n] in
lemma ABD : Nat.card (A n ⊓ B n ⊓ D n : Subgroup (S n)) = 1 := by
  rw [Subgroup.card_eq_one,eq_bot_iff]
  rintro f ⟨⟨ha,hb⟩,hd⟩
  have fa := B_fixes n hb
  have fc := fixes_other hd fa
  have fixed (x : Ω n) (h : x ≠ b n) : f x = x := by
    by_cases h₁ : x = a n
    · exact h₁.symm ▸ fa
    by_cases h₂ : x = c n
    · exact h₂.symm ▸ fc
    exact mem_inside.mp ha x (by simp [h,h₁,h₂])
  change f = 1
  ext x
  by_cases hx : x ≠ b n
  · exact fixed x hx
  have e := not_ne_iff.mp hx
  subst x
  by_contra hn
  exact hn (f.injective (fixed _ hn))

omit [NeZero n] in
lemma ABC (h : 5 ≤ n) : Nat.card (A n ⊓ B n ⊓ C n : Subgroup (S n)) = 1 := by
  haveI : Fact (1 < n) := ⟨by omega⟩
  rw [Subgroup.card_eq_one,eq_bot_iff]
  rintro _ ⟨⟨ha,hb⟩,⟨x,rfl⟩⟩
  have e₁ : (Sum.inl (x.toAdd.1+0) : Ω n) = a n := B_fixes n hb
  have e₂ : (Sum.inr (x.toAdd.2+1) : Ω n) = Sum.inr 1 :=
    mem_inside.mp ha (Sum.inr 1) (by simp [a,b,c])
  have e : x = 1 := Multiplicative.toAdd.injective
    (Prod.ext (by simpa [a] using e₁) (by simpa using e₂))
  rw [e,map_one]; exact Subgroup.one_mem _

end LocalTriple.Model
