import FactorialThreshold.Price

noncomputable section
namespace FactorialThreshold
open Finset Function Module ExteriorSieve
open scoped Classical

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {h : ℕ}

variable [FiniteDimensional K V] {r : ℕ}
  {s t : Finset (Submodule K V)} {A B H S : Submodule K V}

lemma telescope {q N N' w w' r a b v e E : ℕ}
    (hq : 1 ≤ q) (hw : 0 < w') (hc : N * w' ≤ q ^ a * N' * w)
    (hp : a*v + b*e ≤ b*E) (hi : (r*N')^v ≤ w'^v * q^(b*e)) :
    (r*N)^v ≤ w^v * q^(b*E) := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hw v)
  calc
    _ = (r*(N*w'))^v := by rw [←mul_pow,mul_assoc]
    _ ≤ (r*(q^a*N'*w))^v := Nat.pow_le_pow_left (Nat.mul_le_mul_left r hc) _
    _ = (r*N')^v * (w^v*q^(a*v)) := by
      rw [show r*(q^a*N'*w) = r*N'*(w*q^a) by ring,mul_pow,mul_pow w,pow_mul]
    _ ≤ (w'^v*q^(b*e))*(w^v*q^(a*v)) := Nat.mul_le_mul_right _ hi
    _ = (w^v*q^(a*v+b*e))*w'^v := by rw [pow_add];ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq hp))

/-- A sharp finite bound for an arbitrary family of distinct r-spaces,
represented dually. Taking q-logarithms gives
log N ≤ log(w/r) + (r+2h)(rD-wC)/(hC), with k=h+1 and C=choose(r,k). -/
theorem factorial_family [Finite K] (hr : uniform s r) (hp : 0 < r) (hh : 0 < h)
    (hs : s.Nonempty) :
    (r * s.card)^(h*r.choose (h+1)) ≤
    width s^(h*r.choose (h+1)) * Nat.card K ^ ((r+2*h)*pressure s r (h+1)) := by
  generalize he : s.card = n
  induction n using Nat.strong_induction_on generalizing V with
  | h n ih =>
    by_cases hc : 1 < s.card
    · obtain ⟨S,u,a,hu,hnu,hcu,h1,h2⟩ := one_step hr hp hh hc
      have hw := hp.trans_le (width_at_least hu hnu)
      rw [←he]
      exact telescope (show 1 ≤ Nat.card K from Nat.card_pos) hw h1 h2
        (ih u.card (by omega) hu hnu rfl)
    have h0 := card_pos.mpr hs
    rw [show n = 1 by omega,mul_one]
    apply (Nat.pow_le_pow_left (width_at_least hr hs) _).trans
    exact Nat.le_mul_of_pos_right _ (pow_pos Nat.card_pos _)


end FactorialThreshold
end
