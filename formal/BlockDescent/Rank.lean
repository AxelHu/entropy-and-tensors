import BlockDescent.Peak

/-! An exact simultaneous image-size theorem for finite abelian groups. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {H A C : Type*} [AddCommGroup H] [AddCommGroup A] [AddCommGroup C]
    {n k p q : ℕ}

lemma attain_wins [Finite A] [Finite C] [Finite H] (hp : 0 < p) (hq : 0 < q)
    {F : Probe H A C} {S : Submodule ℤ A} {T : Submodule ℤ (Account C)}
    (o : Best (paired F) p q S T) : Attain (Wins o) := by
  letI : Finite (A ⧸ S) := Finite.of_surjective _ S.mkQ_surjective
  letI : Finite (Cash C) := coin_finite Nat.card_pos
  letI : Finite (Account C) := BiasCompression.hom_finite C _
  letI : Finite (Account C ⧸ T) := Finite.of_surjective _ T.mkQ_surjective
  letI : Finite (T →ₗ[ℤ] Cash C) := BiasCompression.hom_finite T _
  letI : Finite (S →ₗ[ℤ] Cash C) := BiasCompression.hom_finite S _
  exact combine (uniform_solves p q (contract o.zero)) (uniform_flip p q (contract o.swap.zero))
    ((hall_iff _ hp hq).mp (expanding o)) (admit_flip ((hall_iff _ hq hp).mp (expanding o.swap)))

theorem rank_exact {ι : Type*} [Finite ι]
    {X Y : ι → Type*} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
    [∀ i, Finite (X i)] [∀ i, Finite (Y i)] [Finite H]
    (F : ∀ i, Probe H (X i) (Y i)) (hp : 0 < p) (hq : 0 < q) :
    ∃ (S : ∀ i, Submodule ℤ (X i)) (b : ℕ),
      (∀ i D, cutCost (F i) p q (S i) ≤ cutCost (F i) p q D) ∧
      ∀ m ≥ b, ∃ w : Board H p q m, ∀ i,
        Nat.card (act (F i) w).range = cutCost (F i) p q (S i) ^ m := by
  letI : ∀ i, Finite (Cash (Y i)) := fun i => coin_finite Nat.card_pos
  letI : ∀ i, Finite (Account (Y i)) := fun i => BiasCompression.hom_finite (Y i) _
  choose S T o using fun i => best (paired (F i)) p q
  obtain ⟨b,hb⟩ := joint (fun i => Wins (o i)) (fun i => uniform_wins (o i))
    (fun i => attain_wins hp hq (o i))
  refine ⟨S,b,fun i D => ?_,fun m hm => ?_⟩
  · obtain ⟨w,hw⟩ := hb (b+1) (Nat.le_succ b)
    exact (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero b)).mp
      ((hw i).value.symm.le.trans (rank_upper (F i) w D))
  · obtain ⟨w,hw⟩ := hb m hm
    exact ⟨w,fun i => (hw i).value⟩

end
end BlockDescent
