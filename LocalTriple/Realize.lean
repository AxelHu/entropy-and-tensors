import LocalTriple.Intersect
import LocalTriple.Width
import LocalTriple.Occurrence

/-! # Every wide factorization yields an offender -/
namespace LocalTriple
open Subgroup ClassThree
variable {K : Type*} [Group K] [Finite K]

omit [Finite K] in
lemma rel_card {Y J : Subgroup K} (h : Y ≤ J) :
    Y.relIndex J * Nat.card Y = Nat.card J := by
  have e := footprint J Y
  rwa [foot_index,inf_eq_right.mpr h] at e

private lemma cancel {a b j t u v : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hy : u*a = j) (hz : v*b = j) (e : j*t = a*b) :
    a*b = u*v*t*t := by
  have eq : u*t = b := by
    apply Nat.eq_of_mul_eq_mul_left ha
    rw [←mul_assoc,mul_comm a u,hy,e]
  have eq' : v*t = a := by
    apply Nat.eq_of_mul_eq_mul_left hb
    rw [←mul_assoc,mul_comm b v,hz,e,mul_comm]
  calc
    _ = v*t*(u*t) := by rw [eq,eq']
    _ = _ := by ring

namespace Env
variable (J Y Z : Subgroup K)
theorem realize (hy : Y ≤ J) (hz : Z ≤ J)
    (e : Nat.card J * Nat.card (Y ⊓ Z : Subgroup K) = Nat.card Y * Nat.card Z)
    (wide : (Y.relIndex J + 1) * (Z.relIndex J + 1) < 2 * Y.relIndex J * Z.relIndex J) :
    ¬ Ing (A J Y Z) (B J Y Z) (C Y Z) (D J Y Z) := by
  rw [chart,intersect Y Z _ _ (ga J Y Z hy),intersect Y Z _ _ (gb J Y Z hz),
    inf_comm (C Y Z),intersect Y Z _ _ (gd J Y Z hy)]
  have h : ∀ g : K, graph Y Z g ∈ A J Y Z ⊓ B J Y Z ↔ g ∈ Y ⊓ Z :=
    fun g => and_congr (ga J Y Z hy g) (gb J Y Z hz g)
  rw [intersect Y Z _ _ h, mul_assoc _ (Nat.card Y),cancel Nat.card_pos Nat.card_pos
    (rel_card hy) (rel_card hz) e,not_le]
  have upper := Nat.mul_le_mul (boundA J Y Z) (boundB J Y Z)
  rw [mul_comm (Z.relIndex J + 1)] at upper
  apply (Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_right (lt_of_le_of_lt upper wide) Nat.card_pos) Nat.card_pos).trans_le
  rw [mul_assoc 2, mul_assoc 2, mul_assoc 2]
  exact Nat.mul_le_mul_right _ (boundX J Y Z)

end Env
theorem possible_of_wide (h : Wide K) : Possible K := by
  obtain ⟨J,Y,Z,hy,hz,e,w⟩ := h
  exact ⟨Env.G Y Z,inferInstance,inferInstance,_,_,_,_,
    ⟨MonoidHom.ofInjective (Env.graph_inj Y Z)⟩,Env.realize J Y Z hy hz e w⟩

end LocalTriple
