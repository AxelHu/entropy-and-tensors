import ExteriorEntropy.Reserve

noncomputable section
namespace ExteriorEntropy
open Finset Function Module ExteriorSieve FactorialThreshold NullWindow
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k h r a d n : ℕ}

variable {s t l : Finset (Submodule K V)} {A S T H U : Submodule K V}

variable {q Q D m w i j b : ℕ}

lemma capacity (hq : 2 ≤ q) (hr : 0 < r) (hw : w+n+2 ≤ q^Q)
    (hs : q^(pad (k+1) r D Q+n) ≤ m)
    (hf : i+j ≤ n+1) (hb : b ≤ (2*D+1)*r) :
    64*((w+i)*q^(b+i)*q^(pad k (r-1) D Q+j)) ≤ m := by
  have ha : 64 ≤ q^6 := Nat.pow_le_pow_left hq 6
  have hh : w+i ≤ q^Q := by omega
  refine le_trans (Nat.mul_le_mul ha (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh)))
    (le_trans ?_ hs)
  rw [←pow_add,←pow_add,←pow_add]
  apply Nat.pow_le_pow_right (by omega)
  have := pad_step hr k D Q
  omega

lemma short_or_pivot [FiniteDimensional K V] [Finite K] (hs : uniform s r)
    (hr : 3 ≤ r) (hw : width s+n+2 ≤ Nat.card K^Q)
    (hn : Nat.card K^(pad (k+2) r D Q+n) ≤ s.card)
    (hu : i+j ≤ n+1) :
    hasPivot s r k (Nat.card K^(pad (k+1) (r-1) D Q+j)) ∨ batchPrice s r k 1 i := by
  have hq := two_field K
  have hp : 0 < r := by omega
  have h8 : 8 ≤ Nat.card K^r := (Nat.pow_le_pow_left hq 3).trans (Nat.pow_le_pow_right Nat.card_pos hr)
  have hc := capacity hq hp hw hn hu (show r ≤ (2*D+1)*r by rw [Nat.succ_mul];omega)
  have h1 := paid_mass hq hp (show width s+2 ≤ Nat.card K^Q by omega) _ _ _ hn
  have h2 : 0 < s.card := lt_of_lt_of_le (pow_pos Nat.card_pos _) hn
  refine pivot_or_batch hs (by omega) h8 h1 ?_
  exact lt_of_lt_of_le (by omega : _ < s.card) (Nat.le_mul_of_pos_right _ (by omega))

lemma split_or_pivot [FiniteDimensional K V] [Finite K] (hs : uniform s r)
    (hr : 3 ≤ r) (hw : width s+n+2 ≤ Nat.card K^Q)
    (hn : Nat.card K^(pad (k+2) r D Q+n) ≤ s.card)
    (hu : i+j = n) (hi : 2*D*r^2 ≤ i) :
    hasPivot s r k (Nat.card K^(pad (k+1) (r-1) D Q+j)) ∨
    batchPrice s r k 1 j ∨ batchPrice s r k (2*D) (i+1) := by
  have hq := two_field K
  have hp : 0 < r := by omega
  have h8 : 8 ≤ Nat.card K^r := (Nat.pow_le_pow_left hq 3).trans (Nat.pow_le_pow_right Nat.card_pos hr)
  have hc := capacity hq hp hw hn (show j+i ≤ n+1 by omega)
    (show r ≤ (2*D+1)*r by rw [Nat.succ_mul];omega)
  have hc' := capacity hq hp hw hn (show i+1+j ≤ n+1 by omega) le_rfl
  have h1 := paid_mass hq hp (show width s+2 ≤ Nat.card K^Q by omega) _ _ _ hn
  have h2 : 0 < s.card := lt_of_lt_of_le (pow_pos Nat.card_pos _) hn
  have he : 2*D*(r-1)*r+r ≤ pad (k+1) (r-1) D Q + i := by
    have h3 := pad_step (by omega : 1 ≤ r-1) k D Q
    have h4 := Nat.mul_le_mul_right r (Nat.mul_le_mul_left (2*D) (Nat.sub_le r 1))
    rw [Nat.succ_mul] at h3
    have h5 : r ≤ pad (k+1) (r-1) D Q := by omega
    nlinarith only [h5,h4,hi]
  refine two_cutoffs hs (by omega) h8 h1 (Nat.pow_le_pow_right Nat.card_pos he) ?_
  exact lt_of_lt_of_le (by omega : _ < s.card) (Nat.le_mul_of_pos_right _ (by omega))

end ExteriorEntropy
end
