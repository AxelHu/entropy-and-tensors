import LocalTriple.Exceptions

/-! # Equivalent short list of orders and isomorphism types -/
namespace LocalTriple
open Subgroup ClassThree
variable {K : Type*} [Group K] [Finite K]

private lemma four {Y Z : Subgroup K} (e : Nat.card K = 4) (h : ¬ Y ≤ Z) (j : ¬ Z ≤ Y) :
    Y.index = 2 := by
  have i := large_index (show Y ≠ ⊤ from fun f => j (f.symm ▸ le_top))
  have l := Nat.mul_le_mul_left Y.index (two_small h)
  rw [index_mul_card,e] at l
  omega

private lemma small8 {Y Z : Subgroup K} (e : Nat.card K = 8) (h : ¬ Y ≤ Z) (j : ¬ Z ≤ Y) :
    Nat.card Y = 2 ∨ Nat.card Y = 4 := by
  have a := two_small h
  have i := large_index (show Y ≠ ⊤ from fun f => j (f.symm ▸ le_top))
  have l := Nat.mul_le_mul_right (Nat.card Y) i
  rw [index_mul_card,e] at l
  have d : Nat.card Y ∣ 2^3 := by
    rw [show 2^3 = 8 from rfl,←e]
    exact Y.card_subgroup_dvd_card
  obtain ⟨k,hk,eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
  rcases k with _|_|_|_|k <;> simp_all
  omega

private lemma eight {Y Z : Subgroup K} (e : Nat.card K = 8) (u : UniquePair K)
    (h : ¬ Y ≤ Z) (j : ¬ Z ≤ Y) : Y.index = 2 := by
  rcases small8 e h j with a|a
  · have b : 2 ∣ Nat.card Z := by
      rcases small8 e j h with e|e
      · rw [e]
      · rw [e];decide
    obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' 2 b
    let T := (zpowers x).map Z.subtype
    have t : Nat.card T = 2 := by
      unfold T
      rw [card_map_of_injective Z.subtype_injective,Nat.card_zpowers,hx]
    have l : T ≤ Z := by rintro _ ⟨z,_,rfl⟩;exact z.property
    exact (h ((u _ _ a t).le.trans l)).elim
  have i := Y.index_mul_card
  rw [a,e] at i
  omega

theorem blocked_of_exceptional (h : Exceptional K) : Blocked K := by
  rcases h with ⟨hc,p,pr,hp⟩|e|e|⟨e,u⟩
  · haveI : Fact p.Prime := ⟨pr⟩
    right
    intro Y Z
    exact (chain hp Y Z).imp_right Or.inl
  · right
    intro Y Z
    by_cases a : Y ≤ Z
    · exact .inl a
    by_cases b : Z ≤ Y
    · exact .inr (.inl b)
    exact .inr (.inr ⟨four e a b,four e b a⟩)
  · exact .inl e
  right
  intro Y Z
  by_cases a : Y ≤ Z
  · exact .inl a
  by_cases b : Z ≤ Y
  · exact .inr (.inl b)
  exact .inr (.inr ⟨eight e u a b,eight e u b a⟩)

theorem possible_iff_not_exceptional : Possible K ↔ ¬ Exceptional K :=
  ⟨fun p h => not_blocked_of_possible p (blocked_of_exceptional h),
    fun h => by_contra fun n => h (exceptional_of_not_possible n)⟩

end LocalTriple
