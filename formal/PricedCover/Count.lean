import PricedCover.Exact

/-! Elementary count of all additive labels, and a union bound
for the exceptional coefficient vectors. -/
namespace PricedCover
open Finset Function LocalDecoder
noncomputable section
variable {p m : ℕ} {I V : Type}

section Count
variable {X : Type} [AddCommGroup X] [Finite X]

lemma grows {H K : Submodule ℤ X} (h : H < K) :
    2 * Nat.card H ≤ Nat.card K := by
  have d : Nat.card H ∣ Nat.card K :=
    AddSubgroup.card_dvd_of_le (show H.toAddSubgroup ≤ K.toAddSubgroup from h.le)
  have lt : Nat.card H < Nat.card K := Set.Finite.card_lt_card (Set.toFinite (K : Set X))
    (show (H : Set X) ⊂ (K : Set X) from h)
  obtain ⟨r,hr⟩ := d
  rw [hr] at lt ⊢
  rw [mul_comm]
  apply Nat.mul_le_mul_left
  by_contra! n
  interval_cases r <;> simp at lt

lemma generate (K H : Submodule ℤ X) (le : H ≤ K) {n : ℕ}
    (big : Nat.card K ≤ 2^n * Nat.card H) :
    ∃ x : Fin n → X, H ⊔ Submodule.span ℤ (Set.range x) = K := by
  induction n generalizing H with
  | zero =>
    have e : H = K := by
      by_contra g
      have a := grows (lt_of_le_of_ne le g)
      have pos : 0 < Nat.card H := Nat.card_pos
      rw [pow_zero,one_mul] at big
      omega
    exact ⟨fun _ => 0,by simp [e]⟩
  | succ n ih =>
    by_cases eq : H = K
    · exact ⟨fun _ => 0,by simp [eq]⟩
    have ex : ∃ u ∈ K, u ∉ H := by
      by_contra! e
      exact eq (le.antisymm e)
    obtain ⟨u,hu,nu⟩ := ex
    let A := Submodule.span ℤ ({u} : Set X)
    have xh : H < H ⊔ A := by
      apply lt_of_le_not_ge le_sup_left
      exact fun h => nu (h (Submodule.mem_sup_right (Submodule.mem_span_singleton_self u)))
    have ab : H ⊔ A ≤ K := sup_le le ((Submodule.span_singleton_le_iff_mem u K).mpr hu)
    rw [pow_succ,mul_assoc] at big
    obtain ⟨x,hx⟩ := ih _ ab (big.trans (Nat.mul_le_mul_left _ (grows xh)))
    have rg : Set.range (Fin.cons u x : Fin (n+1) → X) = insert u (Set.range x) := by
      ext a
      constructor
      · rintro ⟨i,rfl⟩
        cases i using Fin.cases with
        | zero => simp
        | succ j => simp
      rintro (rfl|⟨j,rfl⟩)
      · exact ⟨0,Fin.cons_zero _ _⟩
      · exact ⟨j.succ,Fin.cons_succ _ _ _⟩
    exact ⟨Fin.cons u x, by rw [rg,Submodule.span_insert,←sup_assoc];exact hx⟩

lemma label_count {n : ℕ} (h : Nat.card X ≤ 2^n) :
    Nat.card (Submodule ℤ X) ≤ Nat.card X ^ n := by
  let f := fun x : Fin n → X => Submodule.span ℤ (Set.range x)
  have sf : Surjective f := by
    intro K
    have le : Nat.card K ≤ Nat.card X :=
      Nat.card_le_card_of_injective _ (Submodule.subtype_injective K)
    obtain ⟨x,hx⟩ := generate K ⊥ bot_le (n:=n) (by simpa using le.trans h)
    exact ⟨x,by simpa [f] using hx⟩
  have q := Nat.card_le_card_of_surjective _ sf
  rwa [Nat.card_fun,Nat.card_fin] at q

end Count

lemma count_all (I V : Type) [Fintype I] [Fintype V]
    (p m : ℕ) [NeZero p] :
    Nat.card (I → Obs p m V) ≤ p^(Fintype.card I * p * (m * Fintype.card V)^2) := by
  let n := m * Fintype.card V
  have e : Nat.card (V → Cyc p m) = p^n := by
    rw [Nat.card_fun,Nat.card_zmod,Nat.card_eq_fintype_card,←pow_mul]
  have l : Nat.card (V → Cyc p m) ≤ 2^(p*n) := by
    rw [e,pow_mul 2 p n]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le n
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=I)]
  apply le_trans (Nat.pow_le_pow_left (label_count l) (Fintype.card I))
  rw [e,←pow_mul,←pow_mul]
  apply le_of_eq
  congr 1;unfold n;ring

end
end PricedCover
