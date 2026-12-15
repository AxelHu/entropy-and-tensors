import NullWindow.Reward

noncomputable section
namespace NullWindow
open Finset Function Module ExteriorSieve FactorialThreshold
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}


variable [FiniteDimensional K V] [Finite K] {j b l m : ℕ}
    {Y : Sample K V a j l → Family K V} {S : Finset (Sample K V a j l)}

omit [Finite K] [FiniteDimensional K V] in
lemma pay (hb : 0 < b) (hp : r + d + 2*(j*a)*l ≤ (n-j*a)*l) :
    b*r+d+2*(j*a)*l ≤ ((n-(j*a-b))*b)*l := by
  have h1 : d+2*(j*a)*l ≤ b*(d+2*(j*a)*l) := Nat.le_mul_of_pos_left _ hb
  have h2 := Nat.mul_le_mul_left b hp
  have h3 := Nat.mul_le_mul_right l (Nat.mul_le_mul_left b
    (show n-j*a ≤ n-(j*a-b) by omega))
  rw [mul_comm _ b]
  rw [←mul_assoc b (n-j*a),mul_add b,mul_add b] at h2
  rw [mul_add b] at h1
  omega

lemma weighted_level (hb : 0 < b) (hb' : b+a ≤ j*a) (hn : finrank K V = n)
    (hn' : j*a ≤ n) (hP : fee m j a n k + d + 2*(j*a)*l ≤ (n-j*a)*l)
    (hg : ∀ F ∈ S, ∀ i, b ≤ packetLoss (F i))
    (hr : ∀ F ∈ S, prize m n k (Y F) ≤ b * fee m j a n k) :
    (∑ F ∈ S, Nat.card K ^ prize m n k (Y F)) * Nat.card K ^ d ≤
       Nat.card (Sample K V a j l) := by
  let f := fee m j a n k
  let q := Nat.card K
  have hq : 0 < q := Nat.card_pos
  have h1 := packet_tail (a := a) (d := j*a-b) (b := b) (j := j) (K := K) (V := V)
    (by omega) (by omega) (by omega) (S := ↥S) Subtype.val Subtype.val_injective
    (l := l) (fun x i => hg _ x.property i)
  rw [Nat.card_eq_fintype_card (α := ↥S),Fintype.card_coe,hn] at h1
  have h2 : (∑ F ∈ S, q ^ prize m n k (Y F)) ≤ S.card * q^(b*f) := by
    rw [←smul_eq_mul,←sum_const]
    exact sum_le_sum fun F hF => Nat.pow_le_pow_right hq (hr _ hF)
  refine (Nat.mul_le_mul_right _ h2).trans ?_
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hq (2*(j*a)*l))
  rw [mul_assoc S.card,mul_assoc S.card,←pow_add,←pow_add]
  exact (Nat.mul_le_mul_left S.card (Nat.pow_le_pow_right hq (pay hb hP))).trans h1


end NullWindow
end
