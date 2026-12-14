import FourCopies.Eisenstein
import PolarSigns.Squares

/-! In odd characteristic the nilpotent scalar error can be killed by an odd power. -/
namespace FourCopies
variable {R : Type*} [Ring R]

theorem nil_power {x : R} (h : IsNilpotent (1-x)) (m : ℕ) :
    IsNilpotent (1 - x^m) := by
  induction m with
  | zero => rw [pow_zero,sub_self]; exact ⟨1,by simp⟩
  | succ m ih =>
    have cm := ((Commute.refl x).pow_right m)
    have c : Commute (1-x^m) (x^m*(1-x)) :=
      ((Commute.one_left _).sub_left (Commute.refl _)).mul_right
        ((Commute.one_right _).sub_right ((Commute.one_left _).sub_left cm.symm))
    rw [pow_succ,show (1:R)-x^m*x = (1-x^m) + x^m*(1-x) by noncomm_ring]
    exact c.isNilpotent_add ih (((Commute.one_right _).sub_right cm.symm).isNilpotent_mul_left h)

theorem nil_involution (t : IsUnit (2:R)) {x : R} (h : IsNilpotent (1-x))
    (q : x^2=1) : x=1 := by
  have sq : (1-x)*(1-x)=2*(1-x) := by
    calc
      _ = 2*(1-x)+(x^2-1) := by noncomm_ring
      _ = _ := by rw [q]; simp
  have it (k : ℕ) : (1-x)^(k+1) = 2^k*(1-x) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,ih,mul_assoc,sq,← mul_assoc,pow_succ]
  obtain ⟨n,hn⟩ := h
  have a := it n
  rw [pow_succ,hn,zero_mul] at a
  exact (sub_eq_zero.mp ((t.pow n).mul_right_inj.mp (a.symm.trans (mul_zero _).symm))).symm

theorem dyadic_order_trivial (t : IsUnit (2:R)) {x : R} (h : IsNilpotent (1-x))
    {k : ℕ} (q : x^(2^k) = 1) : x=1 := by
  induction k with
  | zero => simpa using q
  | succ k ih =>
    rw [pow_succ,pow_mul] at q
    exact ih (nil_involution t (nil_power h _) q)

theorem odd_squares [Finite R] (t : IsUnit (2:R)) :
    ∃ a b : ℕ, (a:R)^2+(b:R)^2 = -1 := by
  obtain ⟨a,b,h⟩ := PolarSigns.nil_squares R
  let v : ℕ := a^2+b^2
  have z : IsNilpotent (1 - -(v:R)) := by rw [sub_neg_eq_add]; simpa [v] using h
  have unit := h.isUnit_one_sub
  rw [show 1-(1+((a:R)^2+(b:R)^2)) = -(v:R) by simp [v]] at unit
  obtain ⟨u,hu⟩ := unit
  letI : Finite Rˣ := Finite.of_injective (Units.val : Rˣ → R) Units.val_injective
  have ord : (-(v:R))^orderOf u = 1 := by
    rw [← hu,← Units.val_pow_eq_pow_val,pow_orderOf_eq_one,Units.val_one]
  obtain ⟨k,m,q⟩ := dyadic_factor (orderOf_pos u)
  rw [q,pow_mul] at ord
  have j := dyadic_order_trivial t (nil_power z _) ord
  rw [Odd.neg_pow (show Odd (2*m+1) from ⟨m,rfl⟩),neg_eq_iff_eq_neg] at j
  refine ⟨a*v^m,b*v^m,?_⟩
  have e := congrArg (fun z : ℕ => (z:R))
    (show (a*v^m)^2+(b*v^m)^2 = v^(2*m+1) by
      rw [mul_pow,mul_pow,← add_mul,pow_succ v,mul_comm 2, pow_mul]
      exact mul_comm v _)
  simp only [Nat.cast_pow,Nat.cast_mul,Nat.cast_add] at e
  simpa only [Nat.cast_mul,Nat.cast_pow] using e.trans j

end FourCopies
