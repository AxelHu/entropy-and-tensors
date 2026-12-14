import LocalTriple.Quarter

/-! # The small exceptional groups -/
namespace LocalTriple
open Subgroup ClassThree
variable {K : Type*} [Group K] [Finite K]

def UniquePair (K : Type*) [Group K] : Prop :=
  ∀ Y Z : Subgroup K, Nat.card Y = 2 → Nat.card Z = 2 → Y = Z

def Exceptional (K : Type*) [Group K] : Prop :=
  (IsCyclic K ∧ ∃ p : ℕ, p.Prime ∧ IsPGroup p K) ∨
    Nat.card K = 4 ∨ Nat.card K = 6 ∨ Nat.card K = 8 ∧ UniquePair K

lemma two_small {Y Z : Subgroup K} (h : ¬ Y ≤ Z) : 2 ≤ Nat.card Y := by
  have p : 0 < Nat.card Y := Nat.card_pos
  have n : Nat.card Y ≠ 1 := fun e => h ((card_eq_one.mp e).le.trans bot_le)
  omega

lemma eight_unique (hc : Nat.card K = 8) (b : Blocked K) : UniquePair K := by
  intro Y Z hy hz
  rcases b with h|h
  · omega
  rcases h Y Z with l|l|⟨i,_⟩
  · exact eq_of_le_of_card_ge l (by omega)
  · exact (eq_of_le_of_card_ge l (by omega)).symm
  have e := Y.index_mul_card
  rw [i,hy] at e
  omega

lemma small_noncyclic {p : ℕ} [Fact p.Prime] (n : ¬ Wide K) (hp : IsPGroup p K)
    (nc : ¬ IsCyclic K) : Nat.card K = 4 ∨ Nat.card K = 8 := by
  obtain ⟨x,y,nx,ny⟩ := uncommon nc
  have l : ¬ zpowers x ≤ zpowers y := fun h => nx (h (mem_zpowers x))
  have r : ¬ zpowers y ≤ zpowers x := fun h => ny (h (mem_zpowers y))
  obtain ⟨ep,iy⟩ := incomparable hp n l r
  have ix := (incomparable hp n r l).2
  obtain ⟨t,ht,eq⟩ := half_square ix iy ny
  have nz : t*x⁻¹ ∉ zpowers y :=
    fun h => nx (by simpa using (zpowers y).inv_mem ((zpowers y).mul_mem_cancel_left ht |>.mp h))
  have upper := small_outsider iy (blocked_prime hp n) nz (fourth ix eq)
  have lower : 4 ≤ Nat.card K := by
    have m := two_small l
    rw [←(zpowers x).index_mul_card,ix]
    omega
  obtain ⟨k,e⟩ := IsPGroup.iff_card.mp hp
  rw [ep] at e
  have bound : k ≤ 3 := by
    by_contra! h
    have b := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ k from h)
    omega
  rcases k with _|_|_|_|k <;> simp_all
  omega

theorem exceptional_of_not_possible (n : ¬ Possible K) : Exceptional K := by
  have w := mt possible_of_wide n
  rcases narrow_type w with h|⟨p,pr,h⟩
  · exact .inr (.inr (.inl h))
  by_cases hc : IsCyclic K
  · exact .inl ⟨hc,p,pr,h⟩
  haveI : Fact p.Prime := ⟨pr⟩
  rcases small_noncyclic w h hc with e|e
  · exact .inr (.inl e)
  exact .inr (.inr (.inr ⟨e,eight_unique e (blocked_of_not_wide w)⟩))

end LocalTriple
