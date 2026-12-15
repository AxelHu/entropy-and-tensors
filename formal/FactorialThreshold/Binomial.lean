import FactorialThreshold.Flat

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {r : ℕ}
  {s t : Finset (Submodule K V)} {A B H S : Submodule K V}

lemma choose_difference {a b : ℕ} (hab : a ≤ b) (i : ℕ) :
    a.choose (i+1)+(b-a)*a.choose i ≤ b.choose (i+1) := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Nat.choose_succ_succ,Nat.succ_sub hb, Nat.succ_mul]
    rw [Nat.succ_eq_add_one i]
    have := Nat.choose_le_choose i hb
    omega

set_option maxHeartbeats 900000 in
lemma block_floor {d u : ℕ} (hd : h*u ≤ d) (hu : d+u ≤ r)
    (hh : 0 < h) :
    r*d.choose (h+1) + h*u*(r-u).choose (h+1) ≤ d*r.choose (h+1) := by
  let v := r - u
  have hv : d ≤ v := by omega
  have hv1 : h*u ≤ v := hd.trans hv
  have hv2 : v+u = r := by omega
  by_cases hu0 : u = 0
  · rw [hu0,mul_zero,zero_mul,add_zero]
    exact loose_gap (by omega) h
  have hvpos : h ≤ v := (Nat.le_mul_of_pos_right h (by omega)).trans hv1
  have upt : r*v.choose (h+1) + h*u*v.choose (h+1) ≤ v*r.choose (h+1) := by
    have a := choose_difference (show v ≤ r by omega) h
    rw [show r-v=u by omega] at a
    have b := Nat.choose_succ_right_eq v h
    have c : v.choose (h+1) * (h+1) ≤ v.choose h*v := b.le.trans
      (Nat.mul_le_mul_left _ (Nat.sub_le ..))
    nlinarith only [Nat.mul_le_mul_left v a,Nat.mul_le_mul_left u c,
      congrArg (· * v.choose (h+1)) hv2]
  have low : r*(h*u).choose (h+1) + h*u*v.choose (h+1) ≤ h*u*r.choose (h+1) := by
    have a := choose_difference (show v ≤ r by omega) h
    rw [show r-v=u by omega] at a
    have q : 0 < h*u := Nat.mul_pos hh (by omega)
    have y : v*(h*u-1).choose h ≤ h*u*v.choose h := by
      have t := loose_gap (show h*u ≤ v by omega) (h-1)
      rw [Nat.sub_add_cancel hh] at t
      exact (Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.sub_le ..))).trans t
    have z : r*(h*u-1).choose h ≤ (h+1)*u*v.choose h := by
      have c := Nat.choose_le_choose h (show h*u-1 ≤ v by omega)
      nlinarith only [y,Nat.mul_le_mul_left u c,congrArg (· * (h*u-1).choose h) hv2]
    have e : h*u*(h*u-1).choose h = (h*u).choose (h+1)*(h+1) := by
      convert Nat.add_one_mul_choose_eq (h*u-1) h using 1 <;> rw [Nat.sub_add_cancel q]
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos h)
    nlinarith only [Nat.mul_le_mul_left (h*u*(h+1)) a,Nat.mul_le_mul_left (h*u) z,
      congrArg (r * ·) e]
  by_cases he : r*d.choose h ≤ r.choose (h+1)
  · have hm (a : ℕ) (ha : h*u ≤ a) (hb : a ≤ d) :
        r*a.choose (h+1) + h*u*v.choose (h+1) ≤ a*r.choose (h+1) := by
      induction a,ha using Nat.le_induction with
      | base => exact low
      | succ a ha ih =>
        have he' := (Nat.mul_le_mul_left r (Nat.choose_le_choose h (show a ≤ d by omega))).trans he
        rw [Nat.choose_succ_succ]
        nlinarith only [ih (by omega),he']
    exact hm d hd le_rfl
  have hn : r.choose (h+1) ≤ r*d.choose h := by omega
  have q := choose_difference hv h
  nlinarith only [Nat.mul_le_mul_left (v-d) hn,Nat.mul_le_mul_left r q,upt,
    congrArg (· * r.choose (h+1)) (Nat.sub_add_cancel hv)]


end FactorialThreshold
end
