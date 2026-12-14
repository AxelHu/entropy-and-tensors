import BlockDescent.Orbit

/-! An integral companion polynomial excludes every short-state obstruction. -/
namespace BlockDescent
open Submodule Function Finset
noncomputable section
variable {A C : Type*} [AddCommGroup A] [Finite A] [AddCommGroup C]
    {B L D : ℕ} {U V : A →ₗ[ℤ] C} {x : ℕ → A}

lemma close_back (large : Nat.card A ≤ B) (len : 2*B.factorial < L)
    (e : ∀ i, i < L → U (x (i+1)) + V (x i) = 0)
    (z : x L = x B.factorial - x 0) (h : Injective V) : ∀ i ≤ L, x i = 0 := by
  have bd := fact_size large
  have step (i j : ℕ) (hi : i < L) (hj : j < L) (c : x (L-i) = x (L-j)) :
      x (L-(i+1)) = x (L-(j+1)) := by
    have a := (e (L-(i+1)) (by omega)).trans (e (L-(j+1)) (by omega)).symm
    rw [show L-(i+1)+1 = L-i by omega,show L-(j+1)+1 = L-j by omega,c] at a
    exact h (add_left_cancel a)
  have per := tail (fun i => x (L-i)) large step (n:=L-B.factorial) (by omega) (by omega)
  change x (L-(L-B.factorial+B.factorial)) = x (L-(L-B.factorial)) at per
  rw [show L-(L-B.factorial+B.factorial) = 0 by omega,
      show L-(L-B.factorial) = B.factorial by omega] at per
  have fin : x L = 0 := z.trans (sub_eq_zero.mpr per.symm)
  have aux (i : ℕ) (hi : i ≤ L) : x (L-i) = 0 := by
    induction i with
    | zero => exact fin
    | succ i ih =>
      have a := e (L-(i+1)) (by omega)
      rw [show L-(i+1)+1 = L-i by omega,ih (by omega),map_zero,zero_add] at a
      exact h (a.trans (map_zero _).symm)
  intro i hi
  simpa only [Nat.sub_sub_self hi] using aux (L-i) (Nat.sub_le _ _)

omit [Finite A] in
lemma forward_zero (dp : 0 < D) (len : D ≤ L)
    (e : ∀ i, i < L → U (x (i+1)) + V (x i) = 0)
    (h : Injective U) (fin : x (L-D) = 0) (start : x D = x 0) :
    ∀ i ≤ L, x i = 0 := by
  have last (i : ℕ) (hi : i ≤ D) : x (L-D+i) = 0 := by
    induction i with
    | zero => exact fin
    | succ i ih =>
      have a := e (L-D+i) (by omega)
      rw [ih (by omega),map_zero,add_zero] at a
      exact h (a.trans (map_zero _).symm)
  have per (i : ℕ) (hi : i+D ≤ L) : x (i+D) = x i := by
    induction i with
    | zero => simpa using start
    | succ i ih =>
      have a := (e (i+D) (by omega)).trans (e i (by omega)).symm
      rw [ih (by omega)] at a
      rw [show i+1+D=i+D+1 by omega]
      exact h (add_right_cancel a)
  suffices ∀ n i : ℕ, i ≤ L → L ≤ i+n → x i = 0 from
    fun i hi => this L i hi (by omega)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i hi hn
    by_cases p : L-D ≤ i
    · simpa only [Nat.add_sub_of_le p] using last (i-(L-D)) (by omega)
    rw [←per i (by omega)]
    exact ih (n-D) (by omega) _ (by omega) (by omega)

lemma close_forward (large : Nat.card A ≤ B) (len : 2*B.factorial < L)
    (e : ∀ i, i < L → U (x (i+1)) + V (x i) = 0)
    (z : x L = x B.factorial - x 0) (h : Injective U) : ∀ i ≤ L, x i = 0 := by
  let D := B.factorial
  have bd : B ≤ D := fact_size large
  change 2*D < L at len
  change x L = x D - x 0 at z
  have step (i j : ℕ) (hi : i < L) (hj : j < L) (c : x i = x j) :
      x (i+1) = x (j+1) := by
    have a := (e i hi).trans (e j hj).symm
    rw [c] at a
    exact h (add_right_cancel a)
  have endp : x L = x (L-D) := by
    have t : x (L-D+D) = x (L-D) :=
      tail x large step (n:=L-D) (by omega) (by change L-D+D ≤ L; omega)
    rwa [Nat.sub_add_cancel (by omega : D ≤ L)] at t
  have repeatD : x (D+D) = x D := tail x large step bd (by change D+D ≤ L; omega)
  have eq (i : ℕ) (hi : i ≤ D) : x (D+i) = x (L-D+i) + x i := by
    induction i with
    | zero =>
      rw [Nat.add_zero,Nat.add_zero,←endp,z,sub_add_cancel]
    | succ i ih =>
      apply h
      rw [map_add]
      have a := e (D+i) (by omega)
      rw [ih (by omega),map_add] at a
      have b := e (L-D+i) (by omega)
      have c := e i (by omega)
      apply add_right_cancel (b:=V (x (L-D+i)) + V (x i))
      refine a.trans ?_
      rw [add_add_add_comm,←Nat.add_assoc,b,c,zero_add]
  have t := eq D le_rfl
  rw [repeatD,Nat.sub_add_cancel (by omega : D ≤ L)] at t
  have fin : x L = 0 := add_right_cancel (t.symm.trans (zero_add _).symm)
  exact forward_zero (Nat.factorial_pos B) (by omega : D ≤ L) e h (endp.symm.trans fin)
    (sub_eq_zero.mp (z.symm.trans fin))

end
end BlockDescent
