import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel

/-! Homogenizing a reduced quadratic function without a linear
choice of halves. We record the polar blocks on the cover; the
added last generator records the affine translation. -/
namespace DyadicLift

structure Quad (M B : Type*) [AddCommGroup M] [AddCommGroup B] where
  q : M → B
  b : M → M → B
  zero : q 0=0
  expand : ∀ x y, q (x+y)=q x+q y+b x y
  left : ∀ x y z, b (x+y) z=b x z+b y z

namespace Quad
variable {M N B : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup B]
variable (Q : Quad M B) (P : Quad N B)

lemma symm (x y : M) : Q.b x y=Q.b y x := by
  have p := congrArg Q.q (add_comm x y)
  rw [Q.expand,Q.expand,add_comm (Q.q x)] at p
  exact add_left_cancel p
lemma right (x y z : M) : Q.b x (y+z)=Q.b x y+Q.b x z := by
  rw [Q.symm,Q.left,Q.symm y,Q.symm z]
lemma diag (x y : M) :
    Q.b (x+y) (x+y)=Q.b x x+Q.b y y+Q.b x y+Q.b x y := by
  rw [Q.left,Q.right,Q.right,Q.symm y x]; abel

def odd (x : M) := Q.q x+Q.q x-Q.b x x
theorem odd_add (x y : M) : Q.odd (x+y)=Q.odd x+Q.odd y := by
  simp only [odd,Q.diag,Q.expand]
  abel

def over (x : M) (r : B) := r+r=Q.odd x
def form (x : M) (r : B) := Q.q x-r

theorem homogeneous (x : M) (r : B) (a : Q.over x r) :
    Q.form x r+Q.form x r=Q.b x x := by
  rw [over,odd] at a
  rw [form,show Q.q x-r+(Q.q x-r)=Q.q x+Q.q x-(r+r) by abel,a]
  abel
theorem polar (x y : M) (r s : B) :
    Q.form (x+y) (r+s)=Q.form x r+Q.form y s+Q.b x y := by
  simp only [form,Q.expand]; abel

variable (A : M →+ N) (t : N) (c d : B)

def compare := ∀ x, P.q (A x+t)+d=Q.q x+c
lemma base (p : Q.compare P A t c d) : P.q t+d=c := by
  simpa only [map_zero,zero_add,Q.zero] using p 0
lemma delta (p : Q.compare P A t c d) (x : M) : P.q (A x)+P.b (A x) t=Q.q x := by
  have r := p x
  rw [← base Q P A t c d p,P.expand,add_assoc (P.q (A x)) (P.q t),
    add_comm (P.q t) (P.b (A x) t),← add_assoc,add_assoc] at r
  exact add_right_cancel r

lemma pair (p : Q.compare P A t c d) (x y : M) : P.b (A x) (A y)=Q.b x y := by
  have r := delta Q P A t c d p (x+y)
  rw [map_add,P.expand,P.left,Q.expand,
    ← delta Q P A t c d p x,← delta Q P A t c d p y] at r
  rw [show ∀ a b c d e : B, a+b+c+(d+e)=(a+d+(b+e))+c by intros;abel] at r
  exact add_left_cancel r

theorem transport (p : Q.compare P A t c d) (x : M) (r : B) (h : Q.over x r) :
    let s := r-P.b (A x) t
    P.over (A x) s ∧ P.form (A x) s=Q.form x r ∧ s+P.b (A x) t=r := by
  have e := delta Q P A t c d p x
  dsimp
  refine ⟨?_,?_,by abel⟩
  · rw [over,odd] at h ⊢
    rw [← e,← pair Q P A t c d p] at h
    rw [show ∀ z : B, r-z+(r-z)=r+r-z-z by intros;abel,h]
    abel
  · rw [form,form,←e];abel

theorem affine (surj : ∀ x, ∃ r, Q.over x r) :
    Q.compare P A t c d ↔
      P.q t+d=c ∧ ∀ x r, Q.over x r → ∃ s,
        P.over (A x) s ∧ P.form (A x) s=Q.form x r ∧ s+P.b (A x) t=r := by
  constructor
  · intro p
    exact ⟨base Q P A t c d p, fun x r h => ⟨_, transport Q P A t c d p x r h⟩⟩
  · rintro ⟨g,h⟩ x
    obtain ⟨r,o⟩ := surj x
    obtain ⟨s,_,a,b⟩ := h x r o
    rw [form,form,← b] at a
    rw [← g,P.expand,← sub_add_cancel (Q.q x) (s+P.b (A x) t),← a]
    abel

end Quad
end DyadicLift
