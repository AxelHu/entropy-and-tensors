import SidonLog.TwoAdicLog
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

/-! The two elementary collision exclusions of Section 2: no
nontrivial same-level collision, and a lower-level spacing constraint
from the congruence tag. -/

namespace SidonLog.LevelTests

open TwoAdic

private theorem prime_products {p q r s : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hs : s.Prime) (e : p*q=r*s) :
    (p=r ∧ q=s) ∨ (p=s ∧ q=r) := by
  have hd : p ∣ r*s := e ▸ dvd_mul_right p q
  rcases hp.dvd_mul.mp hd with hl|hr'
  · have h := (Nat.prime_dvd_prime_iff_eq hp hr).mp hl
    subst r
    exact Or.inl ⟨rfl,Nat.mul_left_cancel hp.pos e⟩
  · have h := (Nat.prime_dvd_prime_iff_eq hp hs).mp hr'
    subst s
    exact Or.inr ⟨rfl,Nat.mul_left_cancel hp.pos (e.trans (mul_comm _ _))⟩

/-- Odd dilation and a common level shift cannot produce a new same-level
collision among the integer labels. The upper bounds on the two prime
products are the only size input. -/
theorem same_level (n α t : ℕ) (hα : Odd α)
    (F L : ℕ → ℕ) {p q r s : ℕ}
    (hp : p.Prime) (hr : r.Prime) (hs : s.Prime)
    (hF : ∀ x∈({p,q,r,s} : Finset ℕ), F x ≡ α*L x+t [MOD 2^n])
    (hL : ∀ x∈({p,q,r,s} : Finset ℕ), 5^L x ≡ x [MOD 2^(n+2)])
    (h₁ : p*q<2^(n+2)) (h₂ : r*s<2^(n+2)) (eq : F p+F q=F r+F s) :
    (p=r ∧ q=s) ∨ (p=s ∧ q=r) := by
  have u := (hF p (by simp)).add (hF q (by simp))
  have v := (hF r (by simp)).add (hF s (by simp))
  rw [eq] at u
  have w : α*(L p+L q)+(t+t) ≡ α*(L r+L s)+(t+t) [MOD 2^n] := by
    convert u.symm.trans v using 1 <;> ring
  have c : (2^n).Coprime α := (hα.coprime_two_right.pow_right n).symm
  have eL := Nat.ModEq.cancel_left_of_coprime c (w.add_right_cancel' (t+t))
  have eP := (hL p (by simp)).mul (hL q (by simp))
  have eQ := (hL r (by simp)).mul (hL s (by simp))
  rw [←pow_add] at eP eQ
  have e := eP.symm.trans (((exponent_mod n (L p+L q) (L r+L s)).mpr eL).trans eQ)
  change (p*q)%2^(n+2)=(r*s)%2^(n+2) at e
  rw [Nat.mod_eq_of_lt h₁,Nat.mod_eq_of_lt h₂] at e
  exact prime_products hp hr hs e

/-- An equality with the same largest level on both sides forces
equal lower levels or their separation by a factor at least five. -/
theorem separated_lower_levels (M : ℕ → ℕ) (mon : ∀ k m, k≤m → M k∣M m)
    {n m k a a' b c : ℕ} (hkm : k≤m) (hmn : m≤n) (hM : 15*k≤M k)
    (ha : a ≡ 3*n+1 [MOD M n]) (ha' : a' ≡ 3*n+1 [MOD M n])
    (hb : b ≡ 3*m+1 [MOD M m]) (hc : c ≡ 3*k+1 [MOD M k])
    (eq : a+c=a'+b) : m=k ∨ 5*k≤m := by
  have d₁ := mon k n (hkm.trans hmn)
  have d₂ := mon k m hkm
  have h₁ := (ha.of_dvd d₁).add hc
  have h₂ := (ha'.of_dvd d₁).add (hb.of_dvd d₂)
  rw [eq] at h₁
  have diff := (h₁.symm.trans h₂).add_left_cancel' (3*n+1)
  have dvd := (Nat.modEq_iff_dvd' (by omega : 3*k+1≤3*m+1)).mp diff
  by_contra! both
  have tiny : (3*m+1)-(3*k+1)<M k := by omega
  have pos : 0<(3*m+1)-(3*k+1) := by omega
  exact (lt_irrefl _ (lt_of_le_of_lt (Nat.le_of_dvd pos dvd) tiny))

private theorem marker_exists (n : ℕ) : ∃ j : ℕ, 15*n≤3^j :=
  (pow_unbounded_of_one_lt (15*n) (by decide : (1:ℕ)<3)).imp fun _ h => h.le

private def markerIndex (n : ℕ) := Nat.find (marker_exists n)

/-- The actual level marker from the paper, not an arbitrary increasing
integer modulus. -/
def marker (n : ℕ) : ℕ := 3^markerIndex n

theorem marker_lower (n : ℕ) : 15*n≤marker n := Nat.find_spec (marker_exists n)

theorem marker_divides {k m : ℕ} (h : k≤m) : marker k∣marker m := by
  apply pow_dvd_pow 3
  exact Nat.find_min' (marker_exists k) ((Nat.mul_le_mul_left 15 h).trans (marker_lower m))

theorem marker_upper {n : ℕ} (hn : 0<n) : marker n < 45*n := by
  have h : markerIndex n≠0 := by
    intro e
    have g' := marker_lower n
    unfold marker at g'
    rw [e,pow_zero] at g'
    omega
  have hp : ¬15*n≤3^(markerIndex n-1) :=
    Nat.find_min (marker_exists n) (by
      change markerIndex n-1<markerIndex n
      omega)
  have e : marker n=3^(markerIndex n-1)*3 := by
    unfold marker
    conv_lhs => rw [show markerIndex n=markerIndex n-1+1 by omega,pow_succ]
  rw [e]
  omega

theorem marker_unit (n : ℕ) : (3*n+1).Coprime (marker n) := by
  have h : Nat.Coprime 3 (3*n+1) :=
    (Nat.prime_three.coprime_iff_not_dvd).mpr (by omega)
  exact h.symm.pow_right _

/-- The numerical five-to-one separation with the paper's specific
powers of three as tags. -/
theorem five_to_one {n m k a a' b c : ℕ} (hkm : k≤m) (hmn : m≤n)
    (ha : a ≡ 3*n+1 [MOD marker n]) (ha' : a' ≡ 3*n+1 [MOD marker n])
    (hb : b ≡ 3*m+1 [MOD marker m]) (hc : c ≡ 3*k+1 [MOD marker k])
    (eq : a+c=a'+b) : m=k ∨ 5*k≤m :=
  separated_lower_levels marker (fun _ _ h => marker_divides h) hkm hmn (marker_lower k) ha ha' hb hc eq

/-- An encoded point, keeping the CRT representative and the shift
as inputs. Both must be below the modulus 2^n. -/
def levelPoint (n b t : ℕ) : ℕ :=
  3*n+1+marker n*(2^(n+1)+b+t)

theorem level_bounds {n b t : ℕ} (hn : 0<n) (hb : b<2^n) (ht : t<2^n) :
    2*marker n*2^n≤levelPoint n b t ∧ levelPoint n b t<4*marker n*2^n := by
  have hp : 0<marker n := by have := marker_lower n; omega
  have tag : 3*n+1<marker n := by have := marker_lower n; omega
  have he : 2^(n+1)=2*2^n := by rw [pow_succ,mul_comm]
  unfold levelPoint
  constructor
  · calc
      _ = marker n * 2^(n+1) := by rw [he]; ring
      _ ≤ marker n*(2^(n+1)+b+t) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := Nat.le_add_left _ _
  · calc
      _ < marker n*(2^(n+1)+b+t)+marker n := by linarith
      _ = marker n*(2^(n+1)+b+t+1) := by ring
      _ ≤ marker n*(4*2^n) := Nat.mul_le_mul_left _ (by rw [he]; omega)
      _ = _ := by ring

theorem level_congruence (n b t : ℕ) : levelPoint n b t ≡ 3*n+1 [MOD marker n] := by
  unfold levelPoint
  change (3*n+1+marker n*(2^(n+1)+b+t))%marker n=(3*n+1)%marker n
  exact Nat.add_mul_mod_self_left _ _ _

/-- Two points from earlier levels cannot sum to a point from a level
at least eight steps later. -/
theorem earlier_two_lt {m₁ m₂ n b₁ b₂ b t₁ t₂ t : ℕ}
    (hm₁ : 0<m₁) (hm₂ : 0<m₂) (h₁ : m₁+8≤n) (h₂ : m₂+8≤n)
    (hb₁ : b₁<2^m₁) (hb₂ : b₂<2^m₂) (ht₁ : t₁<2^m₁) (ht₂ : t₂<2^m₂)
    (hb : b<2^n) (ht : t<2^n) :
    levelPoint m₁ b₁ t₁+levelPoint m₂ b₂ t₂<levelPoint n b t := by
  have one {m b' t' : ℕ} (hm : 0<m) (h : m+8≤n) (hb' : b'<2^m) (ht' : t'<2^m) :
      levelPoint m b' t' < marker n*2^n := by
    have modle : marker m≤marker n :=
      Nat.le_of_dvd (by have := marker_lower n; omega) (marker_divides (by omega))
    have powle : 4*2^m≤2^n := by
      rw [show (4:ℕ)=2^2 by decide,←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    calc
      _ < 4*marker m*2^m := (level_bounds hm hb' ht').2
      _ = marker m*(4*2^m) := by ring
      _ ≤ _ := Nat.mul_le_mul modle powle
  have eu := one hm₁ h₁ hb₁ ht₁
  have ev := one hm₂ h₂ hb₂ ht₂
  have low := (level_bounds (show 0<n by omega) hb ht).1
  rw [show 2*marker n*2^n=marker n*2^n+marker n*2^n by ring] at low
  exact (Nat.add_lt_add eu ev).trans_le low

theorem marker_odd (n : ℕ) : Odd (marker n) := (by decide : Odd (3:ℕ)).pow

/-- The integer representative specified by the paper's draw of the
odd dilation has a unique value in [0,2^n), without assuming any
probability or uniformity assertion about that draw. -/
theorem tagged_representative (n target : ℕ) :
    ∃! b : Fin (2^n), 3*n+1+marker n*b.val ≡ target [MOD 2^n] := by
  letI : NeZero (2^n) := ⟨by positivity⟩
  let u : (ZMod (2^n))ˣ := ZMod.unitOfCoprime (marker n) ((marker_odd n).coprime_two_right.pow_right n)
  let z : ZMod (2^n) := (u⁻¹ : (ZMod (2^n))ˣ)*(↑target-(3*(n:ZMod (2^n))+1))
  let b : Fin (2^n) := ⟨z.val,z.val_lt⟩
  have he : (u : ZMod (2^n)) * (u⁻¹ : (ZMod (2^n))ˣ) = 1 := by
    exact congrArg Units.val (mul_inv_cancel u)
  have he' : (u⁻¹ : (ZMod (2^n))ˣ) * (u : ZMod (2^n)) = 1 := by rw [mul_comm,he]
  have c (a : Fin (2^n)) :
      (3*n+1+marker n*a.val ≡ target [MOD 2^n]) ↔
      (3*(n:ZMod (2^n))+1)+(u:ZMod (2^n))*(a.val:ZMod (2^n))=target := by
    rw [←ZMod.natCast_eq_natCast_iff]
    push_cast
    rfl
  have hb : 3*n+1+marker n*b.val ≡ target [MOD 2^n] := by
    apply (c b).2
    change (3*(n:ZMod (2^n))+1)+(u:ZMod (2^n))*(z.val:ZMod (2^n))=target
    rw [ZMod.natCast_zmod_val]
    dsimp [z]
    rw [←mul_assoc,he,one_mul]
    abel
  refine ⟨b,hb,?_⟩
  intro a ha
  apply Fin.ext
  have ha' := (c a).mp ha
  have hb' := (c b).mp hb
  have eq := add_left_cancel (ha'.trans hb'.symm)
  have eq' := congrArg (fun x : ZMod (2^n) => (u⁻¹ : (ZMod (2^n))ˣ)*x) eq
  dsimp only at eq'
  rw [←mul_assoc,←mul_assoc,he',one_mul,one_mul] at eq'
  have hz := (ZMod.natCast_eq_natCast_iff' a.val b.val (2^n)).mp eq'
  rwa [Nat.mod_eq_of_lt a.isLt,Nat.mod_eq_of_lt b.isLt] at hz

/-- The representative has the prescribed shift modulo the power of
two, while the previous lemma retains the power-of-three tag. -/
theorem shifted_congruence {n target : ℕ} {b : Fin (2^n)} (s : ℕ)
    (h : 3*n+1+marker n*b.val ≡ target [MOD 2^n]) :
    levelPoint n b.val s ≡ target+marker n*s [MOD 2^n] := by
  have d : 2^n∣marker n*2^(n+1) :=
    (pow_dvd_pow 2 (Nat.le_succ _)).trans (dvd_mul_left _ _)
  have z : marker n*2^(n+1) ≡ 0 [MOD 2^n] := Nat.modEq_zero_iff_dvd.mpr d
  have hh := (h.add (Nat.ModEq.refl (marker n*s))).add z
  convert hh using 1
  unfold levelPoint
  ring

end SidonLog.LevelTests
