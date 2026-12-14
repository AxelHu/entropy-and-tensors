import PriceDigits.Portfolio
import PriceDigits.Raise
import Mathlib.Tactic.Abel

/-! At the last surviving price, lowering a digit to ordinary copies loses nothing. -/
noncomputable section
namespace PriceDigits
open Multiplicative

variable {J W R : Type*} [Fintype J] [LinearOrder J] [AddCommGroup W] [CommRing R]
  {p : ℕ} [Fact p.Prime] {n : ℕ}
  {w : J → ℝ} {g : J → W} {e : J × Fin n}

theorem Top.lower (h : Top p n g w e) (δ : Multiplicative W →* R)
    (b : ℕ) (kill : (p:R)^(b+1) = 0)
    (a : J → ℕ) (q : ℕ) (nz : inc δ (slot p g e) ^ q * prod δ g a ≠ 0)
    (eq : q • price p w e + cost w a = cost w (greedy p n g w) + b • ((p-1) • price p w e)) :
    inc δ (g e.1) ^ (p^e.2.val * q) * prod δ g a ≠ 0 := by
  induction q generalizing a with
  | zero => simpa using nz
  | succ q ih =>
    let t := bump e.1 (p^e.2.val)
    have ee : q • price p w e + cost w (a+t) =
        cost w (greedy p n g w) + b • ((p-1) • price p w e) := by
      rw [← eq,cost_add,cost_bump,succ_nsmul]
      simp only [price]
      abel
    have nn : inc δ (slot p g e) ^ q * prod δ g (a+t) ≠ 0 := by
      intro no
      obtain ⟨z,hz⟩ := replace_eq p δ (g e.1) e.2.val
      change inc δ (slot p g e) = _ at hz
      rw [prod_add,prod_bump] at no
      have surv : (p:R) * (inc δ (slot p g e) ^ q * prod δ g (a+bump e.1 1)) ≠ 0 := by
        intro hh
        rw [prod_add,prod_bump,pow_one] at hh
        apply nz
        rw [pow_succ]
        linear_combination no + z * hh + inc δ (slot p g e)^q * prod δ g a * hz
      cases b with
      | zero => simp only [zero_add,pow_one] at kill; exact surv (by rw [kill,zero_mul])
      | succ b =>
        have le := h.mixed δ b p (by rw [← pow_succ']; exact kill) _ _ surv
        rw [cost_add,cost_bump,one_smul] at le
        rw [succ_nsmul,succ_nsmul] at eq
        have d : price p w e ≤ (p-1) • price p w e := by
          have nn : 0 ≤ price p w e := nsmul_nonneg (h.pos _).le _
          have a : (1:ℝ) ≤ ↑(p-1) := by exact_mod_cast Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt
          rw [nsmul_eq_mul]
          exact le_mul_of_one_le_left nn a
        linarith [h.pos e.1]
    have n1 := ih _ nn ee
    rw [prod_add,prod_bump] at n1
    rw [Nat.mul_succ,pow_add]
    rw [mul_right_comm,mul_assoc]
    exact n1

theorem Top.extend (h : Top p n g w e) (δ : Multiplicative W →* R)
    (b : ℕ) (kill : (p:R)^(b+1) = 0)
    (nz : (p:R)^b * prod δ g (greedy p n g w) ≠ 0) :
    prod δ g (greedy p n g w + bump e.1 (p^e.2.val * (b*(p-1)))) ≠ 0 := by
  obtain ⟨a,eq⟩ := exists_add_of_le h.prefix
  have z : (p:R)^b * inc δ (slot p g e) * prod δ g a ≠ 0 := by
    intro no
    obtain ⟨z,hz⟩ := replace_eq p δ (g e.1) e.2.val
    change inc δ (slot p g e) = _ at hz
    apply nz
    rw [eq,prod_add,prod_bump]
    rw [hz] at no
    rw [pow_succ] at kill
    linear_combination no - inc δ (g e.1) * z * prod δ g a * kill
  have n1 := raise_slot δ _ h.pzero b kill _ z
  have ce : (1+b*(p-1)) • price p w e + cost w a =
      cost w (greedy p n g w) + b • ((p-1) • price p w e) := by
    rw [eq,cost_add,cost_bump,add_smul,one_smul,mul_smul]
    simp only [price]
    abel
  have l := h.lower δ b kill _ _ n1 ce
  rw [Nat.mul_add,mul_one,pow_add] at l
  rw [prod_add,eq,prod_add,prod_bump,prod_bump]
  rw [mul_right_comm]
  exact l

end PriceDigits
