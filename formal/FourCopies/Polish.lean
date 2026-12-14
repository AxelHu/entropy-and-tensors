import FourCopies.Trace

/-! Contraction over nilpotent filtrations, including powers of two. -/
namespace FourCopies

structure Levels (R : Type*) [Ring R] [StarRing R] where
  mem : ℕ → R → Prop
  all (a : R) : mem 0 a
  stop : ∃ k, ∀ a, mem k a → a = 0
  add {i a b} : mem i a → mem i b → mem i (a+b)
  mul {i j a b} : mem i a → mem j b → mem (i+j) (a*b)
  inv {i a} : mem i a → mem i (star a)

variable {R : Type*} [Ring R] [StarRing R]

def twos (h : IsNilpotent (2:R)) : Levels R where
  mem n a := ∃ z : R, a = 2^n * z
  all a := ⟨a,by simp⟩
  stop := by
    obtain ⟨n,p⟩ := h
    exact ⟨n,by rintro _ ⟨z,rfl⟩; rw [p,zero_mul]⟩
  add := by
    rintro i a b ⟨z,rfl⟩ ⟨w,rfl⟩
    exact ⟨z+w,mul_add _ _ _ |>.symm⟩
  mul := by
    rintro i j a b ⟨z,rfl⟩ ⟨w,rfl⟩
    refine ⟨z*w,?_⟩
    rw [pow_add,mul_assoc,← mul_assoc z,((Commute.ofNat_right z 2).pow_right j).eq]
    simp only [mul_assoc]
  inv := by
    rintro i a ⟨z,rfl⟩
    refine ⟨star z,?_⟩
    rw [star_mul,star_pow,show star (2:R) = 2 by norm_num]
    exact ((Commute.ofNat_right (star z) 2).pow_right i).eq

namespace Levels
variable (l : Levels R)

theorem left {k a} (b : R) (h : l.mem k a) : l.mem k (b*a) := by
  simpa using l.mul (l.all b) h

theorem right {k a} (h : l.mem k a) (b : R) : l.mem k (a*b) := by
  simpa using l.mul h (l.all b)

theorem fixed (f : R → R) (p : R → Prop) (init : p 0)
    (stay : ∀ x, p x → p (f x))
    (step : ∀ x y k, p x → p y → l.mem k (x-y) → l.mem (k+1) (f x - f y)) :
    ∃ x : R, x = f x := by
  have it (k : ℕ) : ∃ x, p x ∧ l.mem k (x-f x) := by
    induction k with
    | zero => exact ⟨0,init,l.all _⟩
    | succ k ih =>
      obtain ⟨x,h,hx⟩ := ih
      exact ⟨f x, stay x h, step x (f x) k h (stay x h) hx⟩
  obtain ⟨k,hk⟩ := l.stop
  obtain ⟨w,_,hw⟩ := it k
  exact ⟨w,sub_eq_zero.mp (hk _ hw)⟩

theorem correction {a : R} (ha : l.mem 1 a) (u g : R) :
    ∃ x : R, x = u * (a - star x * g * x) := by
  refine l.fixed _ (l.mem 1) ?_ ?_ ?_
  · simpa using l.left 0 ha
  · intro x h
    apply l.left
    rw [sub_eq_add_neg,← neg_mul]
    exact l.add ha (l.left _ h)
  · intro x y k hx hy h
    have e := l.mul (l.right (l.inv h) g) hx
    have d := l.mul (l.right (l.inv hy) g) h
    rw [add_comm 1] at d
    have all := l.left (-u) (l.add e d)
    convert all using 1
    rw [star_sub]
    noncomm_ring
end Levels

theorem dyadic_fixed (h : IsNilpotent (2:R)) (t u g : R) :
    ∃ x : R, x = t + 2 * (u*x + star x * g * x) := by
  let l := twos h
  refine l.fixed _ (fun _ => True) trivial (fun _ _ => trivial) ?_
  intro x y k _ _ hxy
  have m : l.mem 1 2 := ⟨1,by simp⟩
  have d := l.add (l.left u hxy) (l.add (l.right (l.right (l.inv hxy) g) x)
      (l.left (star y * g) hxy))
  have all := l.mul m d
  rw [add_comm 1] at all
  convert all using 1
  rw [star_sub]
  noncomm_ring

end FourCopies
