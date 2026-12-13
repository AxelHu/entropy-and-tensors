import LocalTriple.Prime
import Mathlib.GroupTheory.Transfer

/-! # Coprime products in narrow groups -/
namespace LocalTriple
open Subgroup ClassThree
variable {K : Type*} [Group K] [Finite K]

omit [Finite K] in
lemma wide_map {H : Type*} [Group H] {f : K →* H}
    (hf : Function.Injective f) (h : Wide K) : Wide H := by
  obtain ⟨J,Y,Z,hy,hz,e,w⟩ := h
  refine ⟨J.map f,Y.map f,Z.map f,map_mono hy,map_mono hz,?_,?_⟩
  · rw [←map_inf _ _ _ hf,card_map_of_injective hf,card_map_of_injective hf,
      card_map_of_injective hf,card_map_of_injective hf,e]
  · rwa [relIndex_map_map_of_injective _ _ hf,relIndex_map_map_of_injective _ _ hf]

omit [Finite K] in
lemma coprime_inter {Y Z : Subgroup K} (e : Nat.Coprime (Nat.card Y) (Nat.card Z)) :
    Nat.card (Y ⊓ Z : Subgroup K) = 1 :=
  (Nat.Coprime.of_dvd_left (card_dvd_of_le inf_le_left) e).eq_one_of_dvd
    (card_dvd_of_le inf_le_right)

lemma small_product (n : ¬ Wide K) {J Y Z : Subgroup K} (hy : Y ≤ J) (hz : Z ≤ J)
    (a : 2 ≤ Nat.card Y) (b : 2 ≤ Nat.card Z)
    (i : Nat.card (Y ⊓ Z : Subgroup K) = 1) (e : Nat.card J = Nat.card Y * Nat.card Z) :
    (Nat.card Y = 2 ∧ Nat.card Z ≤ 3) ∨ (Nat.card Z = 2 ∧ Nat.card Y ≤ 3) := by
  have uy : Y.relIndex J = Nat.card Z := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α:=Y))
    rw [rel_card hy,e,mul_comm]
  have uz : Z.relIndex J = Nat.card Y := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α:=Z))
    rw [rel_card hz,e]
  exact (small_width b a (fun w => n ⟨J,Y,Z,hy,hz,by rw [i,mul_one,e],
    by rwa [uy,uz]⟩)).symm

lemma no_extra (n : ¬ Wide K) {Y : Subgroup K} [Y.Normal] (a : 4 ≤ Nat.card Y)
    (cop : Nat.Coprime (Nat.card Y) Y.index) : Y = ⊤ := by
  by_contra h
  obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd (mt index_eq_one.mp h)
  haveI : Fact q.Prime := ⟨hq⟩
  obtain ⟨x,ex⟩ := exists_prime_orderOf_dvd_card' q (d.trans Y.index_dvd_card)
  have ix : Nat.card (zpowers x) = q := (Nat.card_zpowers _).trans ex
  have c : Nat.Coprime (Nat.card (zpowers x)) (Nat.card Y) := by
    rw [ix];exact Nat.Coprime.of_dvd_left d cop.symm
  have i := coprime_inter c
  have e := inter_card (zpowers x) Y
  rw [i,mul_one] at e
  have w := small_product n le_sup_left le_sup_right (by rw [ix];exact hq.two_le)
    (by omega : 2 ≤ Nat.card Y) i e
  omega

end LocalTriple
