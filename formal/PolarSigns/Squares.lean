import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.PrimeFin
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Nilpotent.Defs

/-! A sum of two squares equal to minus one up to a nilpotent. -/
namespace PolarSigns

theorem list_divides (l : List ℕ) (d : ℕ) (h : ∀ p ∈ l, p ∣ d) : l.prod ∣ d ^ l.length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    rw [List.prod_cons,List.length_cons,pow_succ']
    exact Nat.mul_dvd_mul (h _ (by simp)) (ih fun q hq => h _ (by simp [hq]))

theorem nil_squares_nat (m : ℕ) (hm : m ≠ 0) : ∃ a b n : ℕ, m ∣ (1+(a^2+b^2))^n := by
  have sq (p : ℕ) : ∃ a b : ℕ, p.Prime → (a : ZMod p)^2 + (b : ZMod p)^2 = -1 := by
    by_cases hp : p.Prime
    · letI := Fact.mk hp
      obtain ⟨a,b,e⟩ := ZMod.sq_add_sq p (-1)
      exact ⟨a.val,b.val,fun _ => by simpa using e⟩
    · exact ⟨0,0,fun h => (hp h).elim⟩
  choose a b h using sq
  have crt (u : ℕ → ℕ) : ∃ x : ℕ, ∀ p ∈ m.primeFactors, (x : ZMod p) = u p := by
    obtain ⟨x,hx⟩ := Nat.chineseRemainderOfFinset u id m.primeFactors
      (fun _ hp => (Nat.mem_primeFactors.mp hp).1.ne_zero)
      (fun _ hp _ hq hne => (Nat.coprime_primes
        (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hq).1).mpr hne)
    exact ⟨x,fun p hp => (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hx p hp)⟩
  obtain ⟨x,hx⟩ := crt a
  obtain ⟨y,hy⟩ := crt b
  refine ⟨x,y,m.primeFactorsList.length,?_⟩
  conv_lhs => rw [← Nat.prod_primeFactorsList hm]
  refine list_divides _ _ ?_
  intro p hp
  have pp := (Nat.mem_primeFactorsList hm).mp hp
  have he := Nat.mem_primeFactors.mpr ⟨pp.1,pp.2,hm⟩
  rw [← ZMod.natCast_eq_zero_iff]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_pow,hx p he,hy p he,h p pp.1,add_neg_cancel]

theorem nil_squares (R : Type*) [Ring R] [Finite R] :
    ∃ a b : ℕ, IsNilpotent (1 + ((a:R)^2 + (b:R)^2)) := by
  have h : (Nat.card R : R) = 0 := by
    rw [← nsmul_one,card_nsmul_eq_zero']
  obtain ⟨a,b,n,w,hw⟩ := nil_squares_nat (Nat.card R) Nat.card_pos.ne'
  refine ⟨a,b,n,?_⟩
  have q := congrArg (fun x : ℕ => (x : R)) hw
  simpa [h] using q

end PolarSigns
