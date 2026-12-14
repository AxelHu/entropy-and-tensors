import LocalTriple.Numerator

/-! # A cyclic third entry in an infinite family of offenders -/
namespace LocalTriple.Model
open ClassThree
variable (n : ℕ) [NeZero n]

theorem offender (h : 5 ≤ n) : ¬ Ing (A n) (B n) (C n) (D n) := by
  unfold Ing
  rw [AB,AC n h,AD,BC,BD,size_A,size_B,CD,ABC n h,ABD,Nat.factorial_succ]
  apply not_le.mpr
  have ht : 6*(n+1) < 2*2*2*n := by omega
  have hp := Nat.mul_lt_mul_of_pos_right ht (Nat.factorial_pos n)
  simpa only [mul_one,mul_assoc] using hp

theorem cyclic_offender (h : 5 ≤ n) (odd : Odd n) :
    ∃ A B C D : Subgroup (S n), IsCyclic C ∧ Nat.card C = 2*n ∧ ¬ Ing A B C D :=
  ⟨A n,B n,C n,D n,cyclic n odd,size_C n,offender n h⟩

theorem degree_seven :
    ∃ A B C D : Subgroup (S 5), IsCyclic C ∧ Nat.card C = 10 ∧ ¬ Ing A B C D :=
  cyclic_offender 5 (by decide) (by decide)

end LocalTriple.Model
