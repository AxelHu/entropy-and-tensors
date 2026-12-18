import Mathlib.Tactic.Positivity
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

/-! The finite compatible residues used for the 2-adic logarithm.
The proof follows the elementary induction on 5^(2^j)-1 in Section 2. -/

namespace SidonLog.TwoAdic

theorem odd_quotient (j : ℕ) :
    ∃ k : ℕ, k%2=1 ∧ 5^(2^j) = 1+2^(j+2)*k := by
  induction j with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ j ih =>
    obtain ⟨k,hk,h⟩ := ih
    refine ⟨k+2^(j+1)*k^2,?_,?_⟩
    · rw [Nat.add_mod,Nat.mul_mod,pow_succ]
      simp [hk]
    · rw [pow_succ 2 j,pow_mul,h]
      simp only [show j+1+2=j+3 by omega]
      rw [show j+3=j+2+1 by omega,pow_succ,
        show j+2=j+1+1 by omega,pow_succ]
      ring

/-- At precision 2^(j+2), a power indexed by 2^k is 1 exactly
when k is at least j. -/
theorem pow_two_modOne (j k : ℕ) :
    5^(2^k) ≡ 1 [MOD 2^(j+2)] ↔ j≤k := by
  obtain ⟨a,ha,eq⟩ := odd_quotient k
  rw [eq,show (1+2^(k+2)*a ≡ 1 [MOD 2^(j+2)]) ↔ (1 ≡ 1+2^(k+2)*a [MOD 2^(j+2)]) from ⟨Nat.ModEq.symm,Nat.ModEq.symm⟩,Nat.modEq_iff_dvd' (by omega)]
  simp only [Nat.add_sub_cancel_left]
  constructor
  · intro h
    by_contra! no
    have dvd' : 2^(k+3) ∣ 2^(j+2) :=
      pow_dvd_pow 2 (by omega)
    have z := dvd'.trans h
    rw [show k+3=k+2+1 by omega,pow_succ] at z
    have hd : 2 ∣ a := (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<2^(k+2)) z)
    exact (by omega : ¬2∣a) hd
  · intro h
    exact (pow_dvd_pow 2 (by omega : j+2≤k+2)).trans (dvd_mul_right _ _)

/-- The exact order of 5 in the unit group at each modulus. -/
theorem order_five (j : ℕ) :
    let u : (ZMod (2^(j+2)))ˣ := ZMod.unitOfCoprime 5 ((by decide : Nat.Coprime 5 2).pow_right _)
    orderOf u = 2^j := by
  let u : (ZMod (2^(j+2)))ˣ := ZMod.unitOfCoprime 5 ((by decide : Nat.Coprime 5 2).pow_right _)
  have link (k : ℕ) : u^(2^k)=1 ↔ j≤k := by
    rw [←pow_two_modOne,←ZMod.natCast_eq_natCast_iff _ _ (2^(j+2)),Nat.cast_pow,Nat.cast_one]
    constructor
    · intro h
      have e := congrArg Units.val h
      simpa [u] using e
    · intro h
      apply Units.ext
      simpa [u] using h
  have di := orderOf_dvd_of_pow_eq_one ((link j).2 le_rfl)
  obtain ⟨k,hk,h⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp di
  have hm : j≤k := (link k).1 (h ▸ pow_orderOf_eq_one u)
  rw [le_antisymm hk hm] at h
  exact h

private theorem four_dvd (j : ℕ) : 4 ∣ 2^(j+2) := by
  change 2^2 ∣ 2^(j+2)
  exact pow_dvd_pow 2 (by omega)

private theorem power_mod_four (a : ℕ) : 5^a%4=1 := by
  calc
    5^a%4 = (5%4)^a%4 := Nat.pow_mod 5 a 4
    _ = 1 := by simp

private theorem exponent_mod (j a b : ℕ) :
    5^a ≡ 5^b [MOD 2^(j+2)] ↔ a ≡ b [MOD 2^j] := by
  let u : (ZMod (2^(j+2)))ˣ := ZMod.unitOfCoprime 5 ((by decide : Nat.Coprime 5 2).pow_right _)
  have he : (u^a=u^b) ↔ 5^a ≡ 5^b [MOD 2^(j+2)] := by
    rw [←ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow]
    constructor
    · intro h
      simpa [u] using congrArg Units.val h
    · intro h
      apply Units.ext
      simpa [u] using h
  rw [←he,pow_eq_pow_iff_modEq,show orderOf u=2^j from order_five j]

/-- The paper's discrete logarithm: precisely one exponent in the
canonical residue range represents each residue 1 modulo 4. -/
theorem exists_unique_log (j p : ℕ) (hp : p%4=1) :
    ∃! k : Fin (2^j), 5^k.val ≡ p [MOD 2^(j+2)] := by
  have mod_bound (a : ℕ) : (a%2^(j+2))/4 < 2^j := by
    have h := Nat.mod_lt a (by positivity : 0<2^(j+2))
    apply (Nat.div_lt_iff_lt_mul (by decide : 0<4)).2
    simpa only [pow_add,show 2^2=4 by decide] using h
  let f (k : Fin (2^j)) : Fin (2^j) := ⟨(5^k.val%2^(j+2))/4,mod_bound _⟩
  have res g h (hg : g%4=1) (hh : h%4=1)
      (e : (g%2^(j+2))/4=(h%2^(j+2))/4) : g ≡ h [MOD 2^(j+2)] := by
    have e₁ : (g%2^(j+2))%4=1 := by rwa [Nat.mod_mod_of_dvd g (four_dvd j)]
    have e₂ : (h%2^(j+2))%4=1 := by rwa [Nat.mod_mod_of_dvd h (four_dvd j)]
    change g%2^(j+2)=h%2^(j+2)
    omega
  have inj : Function.Injective f := by
    intro a b e
    have v := congrArg Fin.val e
    have m := (exponent_mod j a.val b.val).mp
      (res _ _ (power_mod_four _) (power_mod_four _) v)
    apply Fin.ext
    change a.val%2^j=b.val%2^j at m
    rwa [Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] at m
  obtain ⟨k,hk⟩ := (Finite.injective_iff_surjective.mp inj) ⟨(p%2^(j+2))/4,mod_bound _⟩
  have hm := res _ _ (power_mod_four _) hp (congrArg Fin.val hk)
  refine ⟨k,hm,?_⟩
  intro l hl
  apply Fin.ext
  have e := (exponent_mod j l.val k.val).mp (hl.trans hm.symm)
  change l.val%2^j=k.val%2^j at e
  rwa [Nat.mod_eq_of_lt l.isLt,Nat.mod_eq_of_lt k.isLt] at e

/-- Compatibility when passing down from a finer residue exponent. -/
theorem reduction {j k a p : ℕ} (hjk : j≤k) (h : 5^a ≡ p [MOD 2^(k+2)]) :
    5^(a%2^j) ≡ p [MOD 2^(j+2)] :=
  ((exponent_mod j (a%2^j) a).mpr (by
    change (a%2^j)%2^j=a%2^j
    exact Nat.mod_mod _ _)).trans
      (h.of_dvd (pow_dvd_pow 2 (Nat.add_le_add_right hjk 2)))

/-- The logarithm of a number congruent to 5 modulo 8 is odd at every
precision carrying at least one bit. -/
theorem log_odd {j a p : ℕ} (hj : 1≤j) (hp : p%8=5)
    (ha : 5^a ≡ p [MOD 2^(j+2)]) : a%2=1 := by
  have h := ha.of_dvd (pow_dvd_pow 2 (Nat.add_le_add_right hj 2))
  have h' : p ≡ 5^1 [MOD 2^(1+2)] := by
    change p%8=5
    exact hp
  have e := (exponent_mod 1 a 1).mp (h.trans h')
  exact e

end SidonLog.TwoAdic
