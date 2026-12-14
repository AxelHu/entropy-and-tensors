import LocalTriple.Denominator

/-! # Numerator of the symmetric group family -/
namespace LocalTriple.Model
open Equiv Subgroup
variable (n : ℕ) [NeZero n]

lemma AB : Nat.card (A n ⊓ B n : Subgroup (S n)) = 2 := by
  have e : A n ⊓ B n = inside {b n,c n} := by
    apply le_antisymm
    · rintro f ⟨ha,hb⟩
      apply mem_inside.mpr
      intro x hx
      by_cases eq : x = a n
      · exact eq.symm ▸ B_fixes n hb
      · exact mem_inside.mp ha x (by simp_all [A])
    · apply le_inf <;> apply inside_le
      · exact Set.subset_insert _ _
      · simp [a,b,c,Set.subset_def]
  rw [e,size_inside,Set.ncard_insert_of_notMem,Set.ncard_singleton]
  · decide
  · simp [b,c]

lemma AD : Nat.card (A n ⊓ D n : Subgroup (S n)) = 2 := by
  have e : A n ⊓ D n = inside {a n,c n} := by
    apply le_antisymm
    · rintro f ⟨ha,hd⟩
      apply mem_inside.mpr
      intro x hx
      have fixed (w : Ω n) (hw : w ∉ ({a n,c n} : Set (Ω n))) (hb : w ≠ b n) :
          f w = w := mem_inside.mp ha w (by simp_all [A])
      by_contra hn
      have hb : x = b n := by
        by_contra h
        exact hn (fixed x hx h)
      exact hn (f.injective (fixed _ (mt (mem_preserve.mp hd x).mp hx)
        (by rw [←hb];exact hn)))
    · apply le_inf _ (le_preserve _)
      apply inside_le
      simp [Set.subset_def]
  rw [e,size_inside,Set.ncard_insert_of_notMem,Set.ncard_singleton]
  · decide
  · simp [a,c]

lemma BD : Nat.card (B n ⊓ D n : Subgroup (S n)) = n.factorial := by
  have e : B n ⊓ D n = inside ({a n,c n}ᶜ : Set (Ω n)) := by
    apply le_antisymm
    · rintro f ⟨hb,hd⟩
      apply mem_inside.mpr
      intro x hx
      have h : x = a n ∨ x = c n := by simpa [or_iff_not_imp_left] using hx
      rcases h with rfl|rfl
      · exact B_fixes n hb
      · exact fixes_other hd (B_fixes n hb)
    · apply le_inf _ (le_preserve_compl _)
      exact inside_le (Set.compl_subset_compl.mpr (by simp))
  rw [e,size_inside,Set.ncard_compl,Nat.card_sum,zcard,zcard,
    Set.ncard_insert_of_notMem,Set.ncard_singleton]
  · congr 1;omega
  · simp [a,c]

omit [NeZero n] in
lemma AC (h : 5 ≤ n) : Nat.card (A n ⊓ C n : Subgroup (S n)) = 2 := by
  haveI : Fact (1 < n) := ⟨by omega⟩
  let f : ZMod 2 → S n := fun z => shifts n (.ofAdd (z,0))
  have inj : Function.Injective f := by
    intro x y e
    exact congrArg (fun g => g.toAdd.1) (shift_inj n e)
  have e : ((A n ⊓ C n : Subgroup (S n)) : Set (S n)) = Set.range f := by
    ext g
    constructor
    · rintro ⟨ha,⟨x,rfl⟩⟩
      have e₂ : (Sum.inr (x.toAdd.2+1) : Ω n) = Sum.inr 1 :=
        mem_inside.mp ha (Sum.inr 1) (by simp [a,b,c])
      refine ⟨x.toAdd.1,congrArg (shifts n) (Multiplicative.toAdd.injective ?_)⟩
      exact Prod.ext rfl (by symm;simpa using e₂)
    · rintro ⟨x,rfl⟩
      refine ⟨mem_inside.mpr ?_,⟨.ofAdd (x,0),rfl⟩⟩
      rintro (u|v) hu
      · have e : u = 0 ∨ u = 1 := (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) u
        rcases e with rfl|rfl <;> simp [a,b] at hu
      · simp [f,shift_right]
  rw [show Nat.card ↥(A n ⊓ C n : Subgroup (S n)) =
      Nat.card ↥((A n ⊓ C n : Subgroup (S n)) : Set (S n)) from rfl,
    e,Nat.card_range_of_injective inj,zcard]

lemma BC : Nat.card (B n ⊓ C n : Subgroup (S n)) = n := by
  let f : ZMod n → S n := fun z => shifts n (.ofAdd (0,z))
  have inj : Function.Injective f := by
    intro x y e
    exact congrArg (fun g => g.toAdd.2) (shift_inj n e)
  have e : ((B n ⊓ C n : Subgroup (S n)) : Set (S n)) = Set.range f := by
    ext g
    constructor
    · rintro ⟨hb,⟨x,rfl⟩⟩
      have e₁ : (Sum.inl (x.toAdd.1+0) : Ω n) = a n := B_fixes n hb
      refine ⟨x.toAdd.2,congrArg (shifts n) (Multiplicative.toAdd.injective ?_)⟩
      exact Prod.ext (by simpa [a] using e₁.symm) rfl
    · rintro ⟨x,rfl⟩
      refine ⟨mem_inside.mpr ?_,⟨.ofAdd (0,x),rfl⟩⟩
      intro y hy
      have e : y = a n := by simpa using hy
      rw [e];simp [a,f,shift_left]
  rw [show Nat.card ↥(B n ⊓ C n : Subgroup (S n)) =
      Nat.card ↥((B n ⊓ C n : Subgroup (S n)) : Set (S n)) from rfl,
    e,Nat.card_range_of_injective inj,zcard]

end LocalTriple.Model
