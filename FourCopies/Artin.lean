import FourCopies.Trace

/-!
The inverse displacement of a unit differing from one by a trace
is an Artin--Schreier difference modulo traces. The argument does
not assume commutativity or that the displacement is nilpotent.
-/
namespace FourCopies
variable {R : Type*} [Ring R] [StarRing R]

def Art (a : R) := ∃ w : R, Symm w ∧ Match a (w-w*w)

theorem art_tr (x : R) : Art (tr x) :=
  ⟨0,by simp [Symm],x,by simp⟩

theorem Art.add {a b : R} (p : Art a) (q : Art b) : Art (a+b) := by
  obtain ⟨w,hw,z,rfl⟩ := p
  obtain ⟨u,hu,t,rfl⟩ := q
  unfold Symm at *
  refine ⟨w+u,by simp [Symm,hw,hu],z+t+w*u,?_⟩
  simp only [tr,star_add,star_mul,hw,hu]
  noncomm_ring

theorem Art.neg {a : R} (p : Art a) : Art (-a) := by
  obtain ⟨w,hw,z,rfl⟩ := p
  unfold Symm at hw
  refine ⟨-w,by simp [Symm,hw],w*w-z,?_⟩
  simp only [tr,star_sub,star_mul,hw]
  noncomm_ring

theorem Art.square {a : R} (p : Art a) (h : Symm a) : Art (a*a) := by
  have q : Art (a-a*a) := ⟨a,h,Match.refl _⟩
  have e : a*a = a+ -(a-a*a) := by abel
  rw [e]
  exact p.add q.neg

theorem art_power (x : R) {n : ℕ} (pos : 0 < n) : Art (tr x ^ n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have sym (k : ℕ) : Symm (tr x ^ k) := by
      rw [Symm,star_pow,sym_tr x]
    rcases Nat.even_or_odd n with ⟨k,rfl⟩|⟨k,rfl⟩
    · rw [pow_add]
      exact (ih k (by omega) (by omega)).square (sym k)
    · rw [two_mul,pow_succ,pow_add,mul_assoc,← pow_succ, pow_succ']
      rw [← mul_assoc]
      have a := tr_sandwich x (tr x ^ k)
      rw [show star (tr x ^ k) = tr x ^ k from sym k] at a
      rw [← a]
      exact art_tr _

theorem art_product (x : R) (m n : ℕ) (p : 0 < n) :
    Art ((1+tr x)^m * tr x ^ n) := by
  induction m generalizing n with
  | zero => simpa using art_power x p
  | succ k ih =>
    rw [pow_succ,mul_assoc,add_mul,one_mul,← pow_succ',mul_add]
    exact (ih n p).add (ih _ (by omega))

theorem inverse_art [Finite R] {e b : R} (h : Match e 1) (l : b*e = 1) :
    Art (b-1) := by
  obtain ⟨u,rfl⟩ := isUnit_of_mul_isUnit_right (show IsUnit (b*e) by rw [l]; exact isUnit_one)
  letI : Finite Rˣ := Finite.of_injective (Units.val : Rˣ → R) Units.val_injective
  have ord : (u : R)^orderOf u = 1 := by rw [← Units.val_pow_eq_pow_val,pow_orderOf_eq_one,Units.val_one]
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (orderOf_pos u).ne'
  rw [hm,pow_succ] at ord
  have eb : (u : R)*b = 1 := mul_eq_one_comm.mp l
  have bm : b=(u:R)^m := by rw [← mul_one ((u:R)^m),← eb,← mul_assoc,ord,one_mul]
  obtain ⟨x,hx⟩ := h
  have eq : b-1 = -((1+tr x)^m * tr x^1) := by
    have hy : tr x = (u:R)-1 := by rw [hx]; abel
    rw [pow_one,← hx,← bm,hy,mul_sub,l,mul_one]
    abel
  rw [eq]
  exact (art_product x m 1 (by omega)).neg

end FourCopies
