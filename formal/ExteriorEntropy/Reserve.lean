import ExteriorEntropy.Dichotomy

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

variable {q Q D m w : ℕ}

def pad (k r D Q : ℕ) := k*r*(Q+2*D+16)
def start (k D : ℕ) := k+3+2*D*(1+2*D^2)^k

lemma start_degree (k D : ℕ) : k+3 ≤ start k D := Nat.le_add_right ..

lemma start_lower (k D : ℕ) : 2*D ≤ start k D :=
  le_trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) k)) (Nat.le_add_left ..)

lemma start_step (k D : ℕ) : start k D + 1 ≤ start (k+1) D := by
  have h := Nat.mul_le_mul_left (2*D) (Nat.pow_le_pow_right
    (by omega : 1 ≤ 1+2*D^2) (by omega : k ≤ k+1))
  unfold start
  omega

lemma start_small (k : ℕ) (hD : 2 ≤ D) : 5^k+1 ≤ start (k+2) D := by
  have h : 5 ≤ 1+2*D^2 := by nlinarith
  have h1 := Nat.pow_le_pow_left h (k+2)
  have h2 := Nat.pow_le_pow_right (by decide : 1 ≤ 5) (by omega : k ≤ k+2)
  have h3 := Nat.le_mul_of_pos_left ((1+2*D^2)^(k+2)) (by omega : 0 < 2*D)
  unfold start
  omega

lemma start_large (k D : ℕ) : 2*D*(1+2*D^2)^(k+1) ≤ start (k+2) D := by
  apply le_trans _ (Nat.le_add_left ..)
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))

lemma pad_step (hr : 1 ≤ r) (k D Q : ℕ) :
    pad k (r-1) D Q + Q + (2*D+1)*r + 8 ≤ pad (k+1) r D Q := by
  have hh := Nat.mul_le_mul_right (Q+2*D+16) (Nat.mul_le_mul_left k (Nat.sub_le r 1))
  unfold pad
  nlinarith only [hh,hr,Nat.mul_le_mul_left Q hr]

lemma paid_mass (hq : 2 ≤ q) (hr : 0 < r) (hw : w+2 ≤ q^Q) (k D n : ℕ)
    (hs : q^(pad (k+1) r D Q+n) ≤ m) :
    2*(4*(w+2))^r ≤ m := by
  have hb : 4*(w+2) ≤ q^(Q+2) := by
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul hw (by nlinarith)
  refine (Nat.mul_le_mul hq (Nat.pow_le_pow_left hb r)).trans (le_trans ?_ hs)
  rw [←pow_mul,←pow_succ']
  apply Nat.pow_le_pow_right (by omega)
  unfold pad
  have hh := Nat.le_mul_of_pos_left (r*(Q+2*D+16)) (Nat.zero_lt_succ k)
  nlinarith only [hh,hr,Nat.zero_le n,Nat.zero_le (r*D)]

end ExteriorEntropy
end
