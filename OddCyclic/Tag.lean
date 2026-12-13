import ClassThree.Score
import Mathlib.Algebra.Group.Idempotent
import Mathlib.Algebra.Ring.Subring.Basic

/-! # A unit and a sign encode an arbitrary element -/
namespace OddCyclic
variable {R : Type*} [CommRing R] [Finite R]

lemma eventual (a : R) : ∃ n : ℕ, 0 < n ∧ IsIdempotentElem (a ^ n) := by
  obtain ⟨m,n,h,e⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => a ^ i)
  have step (j k : ℕ) (lt : j < k) (eq : a ^ j = a ^ k) :
      ∃ t : ℕ, 0 < t ∧ IsIdempotentElem (a ^ t) := by
    let d := k-j
    have h0 : 0 < d := Nat.sub_pos_of_lt lt
    have base : a ^ j * a ^ d = a ^ j := by
      rw [←pow_add,show j+d=k by unfold d;omega,←eq]
    have it (s : ℕ) : a ^ j * a ^ (s*d) = a ^ j := by
      induction s with
      | zero => simp
      | succ s ih => rw [Nat.succ_mul,pow_add,← mul_assoc,ih,base]
    refine ⟨k*d,Nat.mul_pos (by omega) h0,?_⟩
    have jm : j ≤ k*d := le_trans lt.le (Nat.le_mul_of_pos_right _ h0)
    let r := k*d-j
    have hr : a ^ (k*d) = a ^ r * a ^ j := by
      rw [←pow_add,show r+j=k*d by unfold r;omega]
    change a ^ (k*d) * a ^ (k*d) = a ^ (k*d)
    calc
      _ = a ^ r * (a ^ j * a ^ (k*d)) := by rw [←mul_assoc,←hr]
      _ = _ := by rw [it,←hr]
  exact (lt_or_gt_of_ne h).elim (fun h => step _ _ h e) (fun h => step _ _ h e.symm)

def Closed (I : AddSubgroup R) : Prop := ∀ x ∈ I, ∀ y ∈ I, x*y ∈ I

omit [Finite R] in
lemma Closed.meet {I J : AddSubgroup R} (h : Closed I) (k : Closed J) :
    Closed (I ⊓ J) :=
  fun x hx y hy => ⟨h x hx.1 y hy.1,k x hx.2 y hy.2⟩

omit [Finite R] in
lemma Closed.prod {I : AddSubgroup R} (h : Closed I) {x y : R}
    (hx : x-1 ∈ I) (hy : y-1 ∈ I) : x*y-1 ∈ I := by
  rw [show x*y-1 = (x-1)*(y-1)+(x-1)+(y-1) by ring]
  exact I.add_mem (I.add_mem (h _ hx _ hy) hx) hy

omit [Finite R] in
lemma Closed.pow {I : AddSubgroup R} (h : Closed I) {x : R}
    (hx : x-1 ∈ I) (n : ℕ) : x^n-1 ∈ I := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact h.prod ih hx

omit [Finite R] in
lemma cancellation {x : R} {n : ℕ} (p : 0 < n) (h : IsIdempotentElem (x^n)) :
    Function.Injective (fun y : R => (x + x^n - 1) * y) := by
  intro a b e
  have v : (x + x^n - 1) * (a-b) = 0 := by rw [mul_sub,sub_eq_zero];exact e
  have u : x * (a-b) = (1-x^n) * (a-b) := by
    rw [←sub_eq_zero,←sub_mul,show x-(1-x^n)=x+x^n-1 by ring];exact v
  have ind (i : ℕ) : x^(i+1) * (a-b) = (1-x^n) * (a-b) := by
    induction i with
    | zero => simpa using u
    | succ i ih =>
      rw [pow_succ,mul_assoc,u,mul_left_comm,ih,←mul_assoc,
          show (1-x^n)*(1-x^n) = 1-x^n by
            calc
              _ = 1-x^n-x^n+x^n*x^n := by ring
              _ = _ := by rw [h,sub_add_cancel]]
  have hn := ind (n-1)
  rw [Nat.sub_add_cancel p] at hn
  have f := congrArg (fun r => x^n*r) hn
  dsimp only at f
  rw [←mul_assoc,h,←mul_assoc,mul_sub (x^n) 1,mul_one,h,sub_self,zero_mul] at f
  rw [f,sub_mul,one_mul,f,sub_zero] at hn
  exact sub_eq_zero.mp hn.symm

lemma tag {I : AddSubgroup R} (h : Closed I) {x : R} (hx : x-1 ∈ I) :
    ∃ u s : R, u-1 ∈ I ∧ s-1 ∈ I ∧ IsUnit u ∧ s*s=1 ∧ 2*u-s=2*x-1 := by
  obtain ⟨n,p,id⟩ := eventual x
  have b := h.pow hx n
  let y := x+x^n-1
  have inv : IsUnit y := by
    obtain ⟨z,e⟩ := Finite.surjective_of_injective (cancellation p id) 1
    exact IsUnit.of_mul_eq_one z e
  refine ⟨y,2*x^n-1,?_,?_,inv,?_,?_⟩
  · unfold y
    rw [show x+x^n-1-1 = (x-1)+(x^n-1) by ring]
    exact I.add_mem hx b
  · rw [show 2*x^n-1-1 = (x^n-1)+(x^n-1) by ring]
    exact I.add_mem b b
  · calc
      _ = 4*(x^n*x^n)-4*x^n+1 := by ring
      _ = _ := by rw [id,sub_self,zero_add]
  · unfold y;ring

end OddCyclic
