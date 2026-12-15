import ExteriorSieve.Regime

noncomputable section
namespace ExteriorSieve

variable {n r m h c g q T u L k : ℕ}


lemma grows (hq : 2 ≤ q) (hk : 2*k ≤ r) (ha : (m+2)*2^k*(k+1).factorial ≤ r-k) :
    (m+2)*r^k ≤ q^r := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos (k+1))
  calc
    _ ≤ (k+1).factorial * ((m+2)*(2*(r-k))^k) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    _ = ((m+2)*2^k*(k+1).factorial)*(r-k)^k := by rw [mul_pow];ring
    _ ≤ (r-k)*(r-k)^k := Nat.mul_le_mul_right _ ha
    _ = (r+1-(k+1))^(k+1) := by rw [pow_succ', Nat.add_sub_add_right]
    _ ≤ _ := (Nat.pow_sub_le_descFactorial r (k+1)).trans (by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_le_mul_left _ ((r.choose_le_two_pow _).trans (Nat.pow_le_pow_left hq r)))

lemma lower (hm : 0 < m) (hk : 3 ≤ k) (hr : 2*k ≤ r) (hc : m*r.choose k = r*c) :
    r*r ≤ 64*(r+c) := by
  have s : r.choose 3 ≤ r.choose k := by
    clear hc
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ i _ ih =>
      exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < r)
  calc
    r*(r*r) = r^3 := by ring
    _ ≤ (2*(r+1-3))^3 := Nat.pow_le_pow_left (by omega) _
    _ = 8*(r+1-3)^3 := by rw [mul_pow];norm_num
    _ ≤ 8*r.descFactorial 3 := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial r 3)
    _ = 48*r.choose 3 := by rw [Nat.descFactorial_eq_factorial_mul_choose,show Nat.factorial 3 = 6 from rfl];ring
    _ ≤ 48*(m*r.choose k) := Nat.mul_le_mul_left _ (s.trans (Nat.le_mul_of_pos_left _ hm))
    _ ≤ _ := by rw [hc]; nlinarith

open Filter

/-- Resonance automatically gives all the required numeric hypotheses. -/
lemma standard (hq : 2 ≤ q) (hm : 0 < m) (h : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∀ c, m*r.choose (h+3) = r*c → Regime q (r+c) r m h c := by

  filter_upwards [eventually_ge_atTop 4096, eventually_ge_atTop (2*(h+3)),
    eventually_ge_atTop ((m+2)*2^(h+3)*(h+3+1).factorial + (h+3)),
    eventually_ge_atTop (64*(debit h m + 128))] with r hr hl hu hd c hc
  have ge : 0 < r := by omega
  have l := lower hm (by omega) hl hc
  have b := grows (m := m) (k := h+3) hq hl (Nat.le_sub_of_add_le hu)
  clear hu
  have a : (debit h m + 128)*r ≤ r+c := by
    have z := Nat.mul_le_mul_right r hd
    linarith only [l,z]
  clear hd
  have x : c ≤ m*r^(h+3) := (Nat.le_mul_of_pos_left _ ge).trans
    (hc ▸ Nat.mul_le_mul_left _ (Nat.choose_le_pow r (h+3)) : r*c ≤ m*r^(h+3))
  have y : r ≤ r^(h+3) := by
    exact (pow_one r).symm.le.trans (Nat.pow_le_pow_right ge (by omega))
  rw [add_mul] at a b
  exact ⟨hq,hm,by omega,hc,rfl,l,by omega,by omega,by omega,by omega⟩

end ExteriorSieve
end
