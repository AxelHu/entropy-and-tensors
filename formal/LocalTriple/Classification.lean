import LocalTriple.Large

/-! # Which finite groups can be the third entry of an offender? -/
namespace LocalTriple
open Subgroup ClassThree
variable {K : Type*} [Group K] [Finite K]

private lemma residual {p : ℕ} [Fact p.Prime] (P : Sylow p K) {a m : ℕ}
    (e : Nat.card K = Nat.card (P : Subgroup K) * a * m) : ¬ p ∣ m := by
  have eq := (P : Subgroup K).card_mul_index
  rw [e,mul_assoc] at eq
  have i := Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α:=(P:Subgroup K))) eq
  exact fun d => P.not_dvd_index (i.symm ▸ dvd_mul_of_dvd_right d a)

private lemma full {p : ℕ} [Fact p.Prime] (P : Sylow p K)
    (e : Nat.card K = Nat.card (P : Subgroup K)) : IsPGroup p K := by
  obtain ⟨_,h⟩ := IsPGroup.iff_card.mp P.isPGroup'
  exact IsPGroup.of_card (e.trans h)

theorem narrow_type (n : ¬ Wide K) : Nat.card K = 6 ∨ ∃ p : ℕ, p.Prime ∧ IsPGroup p K := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  let P : Sylow 2 K := Classical.arbitrary _
  let Q : Sylow 3 K := Classical.arbitrary _
  let Y := (P : Subgroup K)
  let Z := (Q : Subgroup K)
  obtain ⟨k,hk⟩ := IsPGroup.iff_card.mp P.isPGroup'
  obtain ⟨l,hl⟩ := IsPGroup.iff_card.mp Q.isPGroup'
  have c : Nat.Coprime (Nat.card Y) (Nat.card Z) := by
    unfold Y Z
    rw [hk,hl]
    exact Nat.Coprime.pow _ _ (by decide)
  obtain ⟨m,e⟩ := c.mul_dvd_of_dvd_of_dvd Y.card_subgroup_dvd_card Z.card_subgroup_dvd_card
  by_cases h : m = 1
  · rw [h,mul_one] at e
    have yp : 0 < Nat.card Y := Nat.card_pos
    have zp : 0 < Nat.card Z := Nat.card_pos
    by_cases hy : Nat.card Y = 1
    · rw [hy,one_mul] at e
      exact .inr ⟨3,by decide,full Q e⟩
    by_cases hz : Nat.card Z = 1
    · rw [hz,mul_one] at e
      exact .inr ⟨2,by decide,full P e⟩
    have a : 2 ≤ Nat.card Y := by omega
    have b : 2 ≤ Nat.card Z := by omega
    have bad := small_product n le_top le_top a b (coprime_inter c) (card_top.trans e)
    have d : Nat.card Y ≠ 2 ∨ Nat.card Z ≠ 2 := by
      by_contra! he
      rw [he.1,he.2] at c
      exact (by decide : ¬ Nat.Coprime 2 2) c
    left
    rw [e]
    rcases bad with ⟨eq,t⟩|⟨eq,t⟩ <;> rw [eq] <;> omega
  obtain ⟨p,hp,d⟩ := Nat.exists_prime_and_dvd h
  haveI : Fact p.Prime := ⟨hp⟩
  have d₂ : ¬ 2 ∣ m := residual P e
  have d₃ : ¬ 3 ∣ m := residual Q (by rw [mul_comm (Nat.card Z)];exact e)
  have lower : 5 ≤ p := by
    have p₀ := hp.two_le
    have p₂ : p ≠ 2 := fun e => d₂ (e ▸ d)
    have p₃ : p ≠ 3 := fun e => d₃ (e ▸ d)
    have p₄ : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
    omega
  exact .inr ⟨p,hp,large_prime n (d.trans (e.symm ▸ dvd_mul_left _ _)) lower⟩

theorem blocked_of_not_wide (n : ¬ Wide K) : Blocked K := by
  rcases narrow_type n with h|⟨p,hp,h⟩
  · exact .inl h
  haveI : Fact p.Prime := ⟨hp⟩
  exact blocked_prime h n

theorem possible_iff_not_blocked : Possible K ↔ ¬ Blocked K :=
  ⟨not_blocked_of_possible,fun h =>
    possible_of_wide (by_contra fun n => h (blocked_of_not_wide n))⟩

theorem possible_iff_wide : Possible K ↔ Wide K :=
  ⟨fun h => by_contra fun n => not_blocked_of_possible h (blocked_of_not_wide n),
    possible_of_wide⟩

end LocalTriple
