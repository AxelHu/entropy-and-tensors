import PrunedPins.Grids

/-! Integer quadratic distance tests. Outside one scale window every choice avoids the test. -/
open Finset
namespace PrunedPins
set_option maxHeartbeats 1200000

open Filter
noncomputable section

def quad (a b c : ℕ) (y : Plane) : ℝ := c*((y 0)^2+(y 1)^2)-2*(a*y 0+b*y 1)

def obs (j : ℕ) : Plane → ℝ :=
  quad j.unpair.1 j.unpair.2.unpair.1 j.unpair.2.unpair.2

theorem indexed (a b c : ℕ) : ∃ j, obs j = quad a b c :=
  ⟨Nat.pair a (Nat.pair b c), by simp [obs]⟩

@[simp] theorem obs_zero (j : ℕ) : obs j 0 = 0 := by simp [obs,quad]

theorem old_exact (j n : ℕ) (u : Pair) :
    ∃ z : ℤ, Q (6*n)*obs j (pt n u) = z := by
  let a := j.unpair.1
  let b := j.unpair.2.unpair.1
  let c := j.unpair.2.unpair.2
  let D := ((B^n : ℕ):ℤ)
  refine ⟨(c:ℤ)*(u.1^2+(u.2:ℤ)^2) - 2*D^3*((a:ℤ)*u.1+(b:ℤ)*u.2),?_⟩
  have d := qp n
  have h : (D:ℝ) = Q n := by simp [D,Q]
  have h' : Q (6*n) = (Q n)^6 := by rw [Q,Q,mul_comm,pow_mul]
  change Q _*quad a b c (pt n u) = _
  rw [h',quad,pt0,pt1]
  push_cast
  rw [h]
  field_simp

theorem old_miss (j n m : ℕ) (u : Pair) (b : Bool) (h : 6*n ≤ m) :
    ¬ Hits b (Q m * obs j (pt n u)) := by
  obtain ⟨z,hz⟩ := old_exact j n u
  have he : Q m * obs j (pt n u) = (((B:ℤ)^(m-6*n))*z:ℤ) := by
    conv_lhs =>
      rw [show Q m = Q (m-6*n)*Q (6*n) by rw [← qadd,Nat.sub_add_cancel h],mul_assoc,hz]
    simp [Q]
  rw [he]
  apply miss_near (i := ((B:ℤ)^(m-6*n))*z) <;> linarith

theorem late_small (j : ℕ) : ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ n > m, ∀ u ∈ grid n,
    ∀ b, ¬ Hits b (Q m * obs j (pt n u)) := by
  let A := (j.unpair.1:ℝ)
  let D := (j.unpair.2.unpair.1:ℝ)
  let C := (j.unpair.2.unpair.2:ℝ)
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hC : 0 ≤ C := Nat.cast_nonneg _
  obtain ⟨N,hN⟩ := (eventually_atTop.1 (qinf.eventually (eventually_gt_atTop (10*(A+D+C)))))
  refine ⟨N,?_⟩
  intro m hm n hn u hu b
  let P := Q m
  let y := pt n u
  have hP := qp m
  have gap : 10*(A+D+C) < P := hN m hm
  have pos (i : Fin 2) : 0 ≤ y i := (all_coords hu i).1
  have small (i : Fin 2) : y i * P^2 ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hP.le (qmono hn.le) 2) (pos i)) ?_
    exact (le_div_iff₀ (pow_pos (qp n) 2)).mp (all_coords hu i).2
  have sq (i : Fin 2) : y i ^2 * P^2 ≤ 1 := by
    have hl : y i ≤ 1 := by
      refine le_trans ?_ (small i)
      exact le_mul_of_one_le_right (pos i) (one_le_pow₀ (qo m))
    nlinarith [mul_le_mul_of_nonneg_left (small i) (pos i)]
  apply miss_near b (i := 0)
  all_goals
    rw [Int.cast_zero,sub_zero]
    change 0 < P at hP
    apply lt_of_mul_lt_mul_right _ hP.le
    have he : obs j (pt n u) = C*(y 0^2+y 1^2)-2*(A*y 0+D*y 1) := rfl
    rw [he]
    have hp : Q m = P := rfl
    rw [hp]
    nlinarith only [gap,hA,hD,hC,
      mul_le_mul_of_nonneg_left (small 0) hA,mul_le_mul_of_nonneg_left (small 1) hD,
      mul_le_mul_of_nonneg_left (sq 0) hC,mul_le_mul_of_nonneg_left (sq 1) hC,
      mul_nonneg hA (mul_nonneg (pos 0) (sq_nonneg P)),
      mul_nonneg hD (mul_nonneg (pos 1) (sq_nonneg P)),
      mul_nonneg hC (mul_nonneg (sq_nonneg (y 0)) (sq_nonneg P)),
      mul_nonneg hC (mul_nonneg (sq_nonneg (y 1)) (sq_nonneg P))]
end

end PrunedPins
