import SidonLog.LevelTests
import Mathlib.Tactic

/-! The two-level candidate congruence and the injective residue
index in §§3–4. The counting/sieving estimates are separate. -/

namespace SidonLog.Candidates

open TwoAdic

private theorem product_unique {a b c d : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (nab : a≠b) (eq : a*d=b*c) : a=c ∧ b=d := by
  have div : a∣b*c := eq ▸ dvd_mul_right a d
  have side := ha.dvd_mul.mp div
  have ac := (Nat.prime_dvd_prime_iff_eq ha hc).mp
    (side.resolve_left fun ab => nab ((Nat.prime_dvd_prime_iff_eq ha hb).mp ab))
  subst c
  exact ⟨rfl,Nat.mul_left_cancel ha.pos (eq.trans (mul_comm _ _)) |>.symm⟩

private theorem mod_products (n : ℕ) (l : ℕ→ℕ) {a b c d : ℕ}
    (log : ∀ x∈({a,b,c,d}:Finset ℕ),5^l x ≡ x [MOD 2^(n+2)])
    (eq : l a+l d ≡ l b+l c [MOD 2^n]) :
    a*d ≡ b*c [MOD 2^(n+2)] := by
  have hd := (log a (by simp)).mul (log d (by simp))
  have hc := (log b (by simp)).mul (log c (by simp))
  rw [←pow_add] at hd hc
  exact hd.symm.trans (((exponent_mod n _ _).mpr eq).trans hc)

theorem ratio_unique (n : ℕ) (l : ℕ→ℕ) {a b c d : ℕ}
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (nab : a≠b)
    (l0 : ∀ x∈({a,b,c,d}:Finset ℕ),5^l x ≡ x [MOD 2^(n+2)])
    (ha' : a*d<2^(n+2)) (hb' : b*c<2^(n+2))
    (eq : l a+l d ≡ l b+l c [MOD 2^n]) : a=c ∧ b=d := by
  have e := mod_products n l l0 eq
  change (a*d)%2^(n+2)=(b*c)%2^(n+2) at e
  rw [Nat.mod_eq_of_lt ha',Nat.mod_eq_of_lt hb'] at e
  exact product_unique ha hb hc nab e

/-- Reduction of an actual matched-lower-level collision recovers
the candidate condition pr=p'q modulo 2^(m+2), even after shifts. -/
theorem candidate_of_collision (m α s t : ℕ) (hα : Odd α)
    (F L : ℕ→ℕ) {p p' q r : ℕ}
    (p0 : F p ≡ α*L p+s [MOD 2^m]) (p1 : F p' ≡ α*L p'+s [MOD 2^m])
    (q0 : F q ≡ α*L q+t [MOD 2^m]) (r0 : F r ≡ α*L r+t [MOD 2^m])
    (l0 : ∀ x∈({p,p',q,r}:Finset ℕ),5^L x ≡ x [MOD 2^(m+2)])
    (eq : F p+F r=F p'+F q) : p*r ≡ p'*q [MOD 2^(m+2)] := by
  have u := p0.add r0
  have v := p1.add q0
  rw [eq] at u
  have h : α*(L p+L r)+(s+t) ≡ α*(L p'+L q)+(s+t) [MOD 2^m] := by
    convert u.symm.trans v using 1 <;> ring
  have cp : (2^m).Coprime α := (hα.coprime_two_right.pow_right m).symm
  exact mod_products m L l0 (Nat.ModEq.cancel_left_of_coprime cp (h.add_right_cancel' _))

/-- No zero discrepancy is possible between disjoint prime bands.
A multiple of 2^(m+2) then forces the stated size threshold. -/
theorem candidate_threshold (m P Q : ℕ) {p p' q r : ℕ}
    (pp : p.Prime) (pp' : p'.Prime) (pq : q.Prime) (ne : p≠p') (diff : p≠q)
    (a : p<2*P) (b : p'<2*P) (c : q<2*Q) (d : r<2*Q)
    (e : p*r ≡ p'*q [MOD 2^(m+2)]) : 2^m<P*Q := by
  have pos : 0<2^(m+2) := by positivity
  have e0 : p*r≠p'*q := fun h => diff (product_unique pp pp' pq ne h).1
  by_contra! bad
  have ha : p*r<2^(m+2) := by
    have u : p*r<(2*P)*(2*Q) := Nat.mul_lt_mul_of_lt_of_lt a d
    have he : (2*P)*(2*Q)≤2^(m+2) := by rw [pow_add]; nlinarith
    exact u.trans_le he
  have hb : p'*q<2^(m+2) := by
    have u : p'*q<(2*P)*(2*Q) := Nat.mul_lt_mul_of_lt_of_lt b c
    have he : (2*P)*(2*Q)≤2^(m+2) := by rw [pow_add]; nlinarith
    exact u.trans_le he
  change (p*r)%2^(m+2)=(p'*q)%2^(m+2) at e
  rw [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at e
  exact e0 e

/-- Distinct matched candidates have distinct high-level logarithmic
differences. In particular multiplication by the inverse of the
odd marker preserves injectivity of the paper's residue index. -/
theorem index_injective (n m : ℕ) (l : ℕ→ℕ)
    {p p' q r P P' Q R : ℕ}
    (pp : p.Prime) (pp' : p'.Prime) (pP : P.Prime)
    (pq : q.Prime) (pr : r.Prime) (pQ : Q.Prime)
    (odd : Odd p) (pn : p≠p') (qn : q≠r)
    (l0 : ∀ x∈({p,p',P,P'}:Finset ℕ),5^l x ≡ x [MOD 2^(n+2)])
    (a : p*P'<2^(n+2)) (b : p'*P<2^(n+2))
    (c : q*R<2^(m+2)) (d : r*Q<2^(m+2))
    (left : p*r ≡ p'*q [MOD 2^(m+2)])
    (right : P*R ≡ P'*Q [MOD 2^(m+2)])
    (eq : l p+l P' ≡ l p'+l P [MOD 2^n]) :
    p=P ∧ p'=P' ∧ q=Q ∧ r=R := by
  obtain ⟨e1,e2⟩ := ratio_unique n l pp pp' pP pn l0 a b eq
  subst P
  subst P'
  have a1 := left.mul_right Q
  have a2 := right.mul_right q
  have md : p*(r*Q) ≡ p*(R*q) [MOD 2^(m+2)] := by
    rw [show p*(r*Q) = (p*r)*Q by ring,show p*(R*q)=(p*R)*q by ring]
    have eq : p'*q*Q=p'*Q*q := by ring
    rw [eq] at a1
    exact a1.trans a2.symm
  have cp := (odd.coprime_two_right.pow_right (m+2)).symm
  have res := Nat.ModEq.cancel_left_of_coprime cp md.symm
  rw [mul_comm R q,mul_comm r Q] at res
  change (q*R)%2^(m+2)=(Q*r)%2^(m+2) at res
  rw [Nat.mod_eq_of_lt c,Nat.mod_eq_of_lt (by simpa [mul_comm] using d)] at res
  obtain ⟨u,v⟩ := product_unique pq pr pQ qn (res.trans (mul_comm _ _))
  exact ⟨rfl,rfl,u,v⟩


/-- The actual marker-shift key. Taking the inverse of the odd
marker does not lose information in Z/(2^n). -/
def markerKey (n a b : ℕ) : ZMod (2^n) :=
  let u := ZMod.unitOfCoprime (LevelTests.marker n)
    ((LevelTests.marker_odd n).coprime_two_right.pow_right n)
  (↑(u⁻¹) : ZMod (2^n))*((a:ZMod (2^n))-(b:ZMod (2^n)))

theorem markerKey_eq_iff {n a b c d : ℕ} :
    markerKey n a b=markerKey n c d ↔ a+d ≡ b+c [MOD 2^n] := by
  let u := ZMod.unitOfCoprime (LevelTests.marker n)
    ((LevelTests.marker_odd n).coprime_two_right.pow_right n)
  let ui : ZMod (2^n) := ↑(u⁻¹)
  have cancel (x y : ZMod (2^n)) : ui*x=ui*y ↔ x=y := by
    constructor
    · intro h
      have k := congrArg (fun t : ZMod (2^n) => (↑u:ZMod (2^n))*t) h
      change (↑u:ZMod (2^n))*(ui*x)=(↑u:ZMod (2^n))*(ui*y) at k
      have en : (↑u:ZMod (2^n))*ui=1 := congrArg Units.val (mul_inv_cancel u)
      rwa [←mul_assoc,←mul_assoc,en,one_mul,one_mul] at k
    · intro h; rw [h]
  change ui*((a:ZMod (2^n))-(b:ZMod (2^n))) =
    ui*((c:ZMod (2^n))-(d:ZMod (2^n))) ↔ _
  rw [cancel,←ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [sub_eq_sub_iff_add_eq_add,add_comm (c:ZMod (2^n))]

/-- All matched-level candidates have residue valuation strictly
less than the lower level. The noncongruence version avoids
postulating a valuation on the integer representatives. -/
theorem shallow_key (m : ℕ) (l : ℕ→ℕ) {p p' q r : ℕ}
    (odd : Odd p) (qn : q≠r)
    (la : 5^l p ≡ p [MOD 2^(m+2)]) (lb : 5^l p' ≡ p' [MOD 2^(m+2)])
    (a : q<2^(m+2)) (b : r<2^(m+2))
    (pair : p*r ≡ p'*q [MOD 2^(m+2)]) :
    ¬(l p ≡ l p' [MOD 2^m]) := by
  intro eq
  have top := la.symm.trans (((exponent_mod m _ _).mpr eq).trans lb)
  have same := pair.trans ((top.symm).mul_right q)
  have cp : (2^(m+2)).Coprime p := (odd.coprime_two_right.pow_right _).symm
  have out := Nat.ModEq.cancel_left_of_coprime cp same
  change r%2^(m+2)=q%2^(m+2) at out
  rw [Nat.mod_eq_of_lt b,Nat.mod_eq_of_lt a] at out
  exact qn out.symm

end SidonLog.Candidates
