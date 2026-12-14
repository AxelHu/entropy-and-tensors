import FourCopies.Period
import Mathlib.Tactic.IntervalCases

/-! Four is attained already for rank one modulo four. -/
namespace FourCopies

theorem binary {R : Type*} [Ring R] [StarRing R] [Finite R] (two : (2:R) = 0)
    {e : R} (s : Symm e) (u : IsUnit e) (p : Reach e 1 ∧ Reach 1 e) :
    Works e 2 := by
  have t : ∀ a : R, -a=a := by
    intro a
    rw [neg_eq_iff_add_eq_zero,← two_mul,two,zero_mul]
  have q := (pair_test s u).mpr p
  unfold ac at q
  rw [t,t] at q
  change Similar (twin (1:R)) (twin e) at q
  rw [twin_one] at q
  rwa [Works,two_scalar]

local instance : StarRing (ZMod 4) where
  star := id
  star_involutive _ := rfl
  star_mul _ _ := mul_comm _ _
  star_add _ _ := rfl

theorem not_two : ¬ Works (-1:ZMod 4) 2 := by
  rintro ⟨x,hx⟩
  have e := congrArg (fun m : Two (ZMod 4) => m 0 0) hx
  simp [Matrix.star_eq_conjTranspose,Matrix.mul_apply,Fin.sum_univ_two] at e
  have q : ∀ x y : ZMod 4, star x * x + star y * y ≠ -1 := by decide
  exact q _ _ e

theorem sharp (n : ℕ) : Works (-1:ZMod 4) n ↔ 4 ∣ n := by
  have s : Symm (-1:ZMod 4) := rfl
  have u : IsUnit (-1:ZMod 4) := isUnit_one.neg
  have m : Match (-1:ZMod 4) 1 := ⟨-1,by decide⟩
  have v : Works (-1:ZMod 4) 4 :=
    (four_layout _).mpr (positive_four s u (mixed s u m))
  refine ⟨fun w => ?_,multiple v⟩
  have g := gcd_works u w v
  have d := Nat.gcd_dvd_right n 4
  have alts : n.gcd 4 ∣ 2 ∨ n.gcd 4 = 4 := by
    generalize n.gcd 4 = b at *
    have lr := Nat.le_of_dvd (by decide : 0<4) d
    interval_cases b <;> first | decide | contradiction
  rcases alts with h|e
  · exact (not_two (multiple g h)).elim
  · rw [← e]; exact Nat.gcd_dvd_left _ _

end FourCopies
