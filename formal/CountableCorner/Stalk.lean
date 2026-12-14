import CountableCorner.RegularPower

/-! Elementary calculations with clopen patches and one germ at a time. -/
namespace CountableCorner
open LayerCriterion
noncomputable section
variable {R : Type*} [CommRing R] {m : Ideal R}

def Div (m : Ideal R) (a b : R) := ∃ s ∉ m, a ∣ s*b
def GermZero (m : Ideal R) (a : R) := ∃ s ∉ m, s*a = 0
def Principal (m : Ideal R) := ∃ p ∈ m, ∀ r ∈ m, Div m p r
def FieldAt (m : Ideal R) := ∀ r ∈ m, GermZero m r

def Off (m : Ideal R) (e : R) := e ∉ m ∧ e*e=e

lemma minus (hm : m.IsPrime) {x : R} (hx : x ∈ m) : 1-x ∉ m :=
  fun g => hm.one_notMem (by simpa using m.add_mem g hx)

lemma in_of_off {e : R} (hm : m.IsPrime) (h : Off m e) : 1-e ∈ m := by
  have z : e*(1-e) ∈ m := by rw [mul_sub,mul_one,h.2,sub_self];exact m.zero_mem
  exact (hm.mem_or_mem z).resolve_left h.1

lemma stabilize (d : RegularPowers R) (a : R) :
    ∃ (e : R) (k : ℕ), e*e = e ∧ a ∣ e ∧ e * a^k = a^k := by
  obtain ⟨n,b,hb⟩ := d a
  have t (k : ℕ) : (a*b)^k * a^n = a^n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',mul_assoc,ih,mul_comm,←mul_assoc,←pow_succ,← hb]
  let e := (a*b)^(n+1)
  have v : a^n ∣ e := by
    dsimp [e]
    rw [mul_pow]
    exact dvd_mul_of_dvd_left (pow_dvd_pow a (by omega)) _
  refine ⟨e,n,?_,dvd_trans (dvd_mul_right _ b) (dvd_pow_self _ (by omega)),t (n+1)⟩
  obtain ⟨z,hz⟩ := v
  calc
    e * e = e*(a^n*z) := by rw [←hz]
    _ = e := by rw [←mul_assoc,show e*a^n = a^n from t _,hz]

lemma patch (d : RegularPowers R) (hm : m.IsPrime) {a : R} (ha : a ∉ m) :
    ∃ e : R, Off m e ∧ a ∣ e := by
  obtain ⟨e,k,u,v,w⟩ := stabilize d a
  exact ⟨e,⟨fun g => (show a^k ∉ m from (by
    clear w
    induction k with
    | zero => simpa using hm.one_notMem
    | succ k ih => rw [pow_succ];exact hm.mul_notMem ih ha))
    (by rw [←w];exact m.mul_mem_right _ g),u⟩,v⟩

lemma kill_pow (d : RegularPowers R) (hm : m.IsPrime) {a : R} (ha : a ∈ m) :
    ∃ e : R, Off m e ∧ ∃ k : ℕ, e*a^k = 0 := by
  obtain ⟨e,k,u,v,w⟩ := stabilize d a
  obtain ⟨b,hb⟩ := v
  exact ⟨1-e,⟨minus hm (by rw [hb];exact m.mul_mem_right _ ha),
    by rw [mul_sub,mul_one,sub_mul,one_mul,u,sub_self,sub_zero]⟩,k,
    by rw [sub_mul,one_mul,w,sub_self]⟩

lemma shift {x y b : R} (h : Div m x y) (ey : y ∣ b) : Div m x b := by
  obtain ⟨s,u,v⟩ := h
  exact ⟨s,u,dvd_trans v (mul_dvd_mul_left _ ey)⟩

lemma local_trans (hm : m.IsPrime) {x y z : R} (h : Div m x y) (k : Div m y z) :
    Div m x z := by
  obtain ⟨s,u,v⟩ := h
  obtain ⟨t,w,j⟩ := k
  exact ⟨s*t,hm.mul_notMem u w,by
    rw [mul_assoc];exact dvd_trans v (mul_dvd_mul_left _ j)⟩

lemma patch_dvd (d : RegularPowers R) (hm : m.IsPrime) {x y : R} (h : Div m x y) :
    ∃ e : R, Off m e ∧ x ∣ e*y := by
  obtain ⟨s,u,v⟩ := h
  obtain ⟨e,j,w⟩ := patch d hm u
  exact ⟨e,j,dvd_trans v (mul_dvd_mul_right w _)⟩

end
end CountableCorner
