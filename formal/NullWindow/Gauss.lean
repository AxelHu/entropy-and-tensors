import NullWindow.Grass
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}


variable {q : ℕ}

lemma rolls_step (q r a : ℕ) :
    rolls q (r+1+a) (r+1) = (q^(r+a+1)-1) * q^r * rolls q (r+a) r := by
  unfold rolls
  rw [Fin.prod_univ_succ,add_right_comm r 1 a]
  have h (i : Fin r) :
      q^(r+a+1)-q^i.succ.val = q*(q^(r+a)-q^i.val) := by
    rw [Fin.val_succ,pow_succ,pow_succ,Nat.mul_sub_left_distrib]
    rw [mul_comm q,mul_comm q]
  simp only [h,Fin.val_zero,pow_zero,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    mul_assoc]

lemma rolls_pos (hq : 1 < q) (r : ℕ) : 0 < rolls q r r := by
  apply prod_pos
  intro i _
  exact Nat.sub_pos_of_lt (pow_lt_pow_right₀ hq i.isLt)

def qprod (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => (q^(n+1)-1) * qprod q n

lemma qprod_pos (hq : 1 < q) (n : ℕ) : 0 < qprod q n := by
  induction n with
  | zero => exact one_pos
  | succ n ih =>
    rw [qprod]
    exact Nat.mul_pos (Nat.sub_pos_of_lt (one_lt_pow₀ hq (Nat.succ_ne_zero n))) ih

lemma rolls_ratio (q r a : ℕ) :
    rolls q (r+a) r * qprod q a * qprod q r = rolls q r r * qprod q (r+a) := by
  induction r with
  | zero => simp [rolls,qprod]
  | succ r ih =>
    have he := rolls_step q r 0
    rw [Nat.add_zero,Nat.add_zero] at he
    rw [rolls_step,he,add_right_comm r 1 a,qprod,qprod]
    calc
      _ = ((q^(r+a+1)-1) * q^r * (q^(r+1)-1)) *
          (rolls q (r+a) r * qprod q a * qprod q r) := by ac_rfl
      _ = _ := by rw [ih];ac_rfl

def gauss (q r a : ℕ) : ℝ := qprod q (r+a) / ((qprod q r : ℝ)*qprod q a)

lemma gauss_pos (hq : 1 < q) (r a : ℕ) : 0 < gauss q r a := by
  have h (n) : 0 < (qprod q n : ℝ) := by exact_mod_cast qprod_pos hq n
  exact div_pos (h _) (mul_pos (h _) (h _))

/-- Exact Gaussian normalization, with the two arguments dimension and codimension. -/
theorem card_planes [FiniteDimensional K V] [Finite K] (hn : finrank K V = r+a) :
    (Nat.card (Planes K V r) : ℝ) = gauss (Nat.card K) r a := by
  have hq : 1 < Nat.card K := Finite.one_lt_card
  have h (n) : 0 < (qprod (Nat.card K) n : ℝ) := by exact_mod_cast qprod_pos hq n
  rw [gauss,eq_div_iff (mul_pos (h _) (h _)).ne']
  suffices Nat.card (Planes K V r) * (qprod (Nat.card K) r * qprod (Nat.card K) a)
      = qprod (Nat.card K) (r+a) by exact_mod_cast this
  apply Nat.eq_of_mul_eq_mul_left (rolls_pos hq r)
  rw [←rolls_ratio,←grass_frames hn]
  ac_rfl


end NullWindow
end
