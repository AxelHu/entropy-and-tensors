import CountableCorner.Luzin

namespace CountableCorner.Gap
open Cardinal Ordinal Filter Classical
noncomputable section

theorem hit (f : S → ℕ) :
    ∃ a b n u, f a ≤ n ∧ f b ≤ n ∧ A a n u ∧ B b n u := by
  letI : Infinite S := Cardinal.aleph0_le_mk_iff.mp (by rw [size];exact aleph0_lt_aleph_one.le)
  obtain ⟨k,w⟩ := Cardinal.exists_infinite_fiber f (by rw [size,Cardinal.mk_nat];exact aleph0_lt_aleph_one)
  obtain ⟨X,hX,x⟩ := (Set.infinite_coe_iff.mp w).exists_subset_card_eq (k+2)
  have l : X.Nonempty := Finset.card_pos.mp (by omega)
  let a := X.max' l
  have ma : a ∈ X := Finset.max'_mem X l
  let Y := X.erase a
  let v : ↥Y → Prev a := fun b => ⟨b.val,lt_of_le_of_ne (X.le_max' _
    (Finset.mem_erase.mp b.property).2) (Finset.mem_erase.mp b.property).1⟩
  have good : ∃ b : ↥Y, k ≤ key a (v b) := by
    by_contra! n
    let g : ↥Y → Fin k := fun b => ⟨_,n b⟩
    have i : Function.Injective g := by
      intro b c e
      have u : v b = v c := unique a (congrArg Fin.val e)
      exact Subtype.ext (congrArg (fun z : Prev a => z.val) u)
    have q := Fintype.card_le_of_injective g i
    rw [Fintype.card_fin, Fintype.card_coe,show Y = X.erase a from rfl,Finset.card_erase_of_mem ma] at q
    omega
  obtain ⟨b,hb⟩ := good
  have m : f a=k := hX ma
  have p : f (v b).val = k := hX (Finset.mem_erase.mp b.property).2
  have k' := le_trans hb (room a (v b)).choose_spec.1
  exact ⟨a,(v b).val,row a (v b),_,by rw [m];exact k',by rw [p];exact k',
    ⟨v b,rfl,rfl⟩,rfl⟩

end
end CountableCorner.Gap
