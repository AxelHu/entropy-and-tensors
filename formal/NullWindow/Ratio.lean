import NullWindow.Gauss

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}


variable {q m t : ℕ}

def factor (q n : ℕ) : ℝ := (q:ℝ)^(n+1) - 1

lemma factor_pos (hq : 1 < q) (n : ℕ) : 0 < factor q n := by
  have h : (1:ℝ) < q := by exact_mod_cast hq
  exact sub_pos.mpr (one_lt_pow₀ h (Nat.succ_ne_zero n))

lemma qstep (hq : 1 < q) (n : ℕ) :
    (qprod q (n+1):ℝ) = factor q n * qprod q n := by
  rw [qprod,Nat.cast_mul,Nat.cast_sub (one_lt_pow₀ hq (Nat.succ_ne_zero n)).le,Nat.cast_pow,Nat.cast_one]
  rfl

lemma gauss_right (hq : 1 < q) (r a : ℕ) :
    gauss q r (a+1) = gauss q r a * (factor q (r+a)/factor q a) := by
  have h1 := (factor_pos hq a).ne'
  have h2 (n) : (qprod q n : ℝ) ≠ 0 := by exact_mod_cast (qprod_pos hq n).ne'
  unfold gauss
  rw [←add_assoc,qstep hq (r+a),qstep hq a]
  field_simp

lemma gauss_swap (hq : 1 < q) (r d : ℕ) :
    gauss q (r+1) d = gauss q r (d+1) * (factor q d/factor q r) := by
  have h1 := (factor_pos hq r).ne'
  have h2 := (factor_pos hq d).ne'
  have h3 (n) : (qprod q n : ℝ) ≠ 0 := by exact_mod_cast (qprod_pos hq n).ne'
  unfold gauss
  rw [add_right_comm r 1 d,←add_assoc r d 1,qstep hq r,qstep hq d]
  field_simp

def phaseMass (q m k t r c a : ℕ) : ℝ :=
  gauss q (r+a) (c-a) * (gauss q r a)^t / (q:ℝ)^(m*(r+a).choose k)

def growth (q m h t r a d : ℕ) : ℝ :=
  (factor q d/factor q (r+a)) * (factor q (r+a)/factor q a)^t /
    (q:ℝ)^(m*(r+a).choose h)

lemma mass_pos (hq : 1 < q) (m k t r c a : ℕ) : 0 < phaseMass q m k t r c a := by
  have h : (0:ℝ) < q := by exact_mod_cast Nat.lt_trans Nat.zero_lt_one hq
  exact div_pos (mul_pos (gauss_pos hq _ _) (pow_pos (gauss_pos hq _ _) _)) (pow_pos h _)

lemma growth_pos (hq : 1 < q) (m h t r a d : ℕ) : 0 < growth q m h t r a d := by
  have hx : (0:ℝ) < q := by exact_mod_cast Nat.lt_trans Nat.zero_lt_one hq
  exact div_pos (mul_pos (div_pos (factor_pos hq _) (factor_pos hq _))
    (pow_pos (div_pos (factor_pos hq _) (factor_pos hq _)) _)) (pow_pos hx _)

lemma mass_step (hq : 1 < q) (m h t r a : ℕ) {c d : ℕ} (hc : c = a + 1 + d) :
    phaseMass q m (h+1) t r c (a+1) =
      phaseMass q m (h+1) t r c a * growth q m h t r a d := by
  unfold phaseMass growth
  rw [show c - (a+1) = d by omega,show c-a=d+1 by omega,←add_assoc r a 1,
    gauss_swap hq,gauss_right hq r a,mul_pow,Nat.choose_succ_succ,mul_add,pow_add]
  rw [←mul_div_mul_comm]
  congr 1 <;> ac_rfl


end NullWindow
end
