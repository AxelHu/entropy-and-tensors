import ReplicaBounds.Rank

/-!
The same seven wires give a sign reversal in every member of the
delayed-zero family. Only the first two coordinates on each side
of the chart and four distinguished replica rows enter the proof.
-/

namespace ReplicaBounds
namespace Toggle

structure Port where
  a : Bit
  b : Bit
  c : Bit
  d : Bit

theorem derivative (x y z w : Port)
    (h₁ : x.a = w.a)
    (h₂ : x.b = z.b)
    (h₅ : y.a + y.c = w.a + w.c)
    (h₆ : x.b + x.c = z.b + z.c)
    (h₇ : x.a + x.b + x.c = w.a + w.b + w.c)
    (h₁₁ : y.a + y.b + y.d = z.a + z.b + z.d)
    (h₁₅ : y.a + y.b + y.c + y.d = z.a + z.b + z.c + z.d) :
    x.b + y.a + w.a + w.b = 0 := by
  have hc : x.c = z.c := by rw [h₂] at h₆; exact add_left_cancel h₆
  have hd : y.c = z.c := by
    rw [add_right_comm (y.a+y.b), add_right_comm (z.a+z.b), h₁₁] at h₁₅
    exact add_left_cancel h₁₅
  have he : x.b + z.c = w.b + w.c := by
    rw [add_assoc,add_assoc w.a,h₁,hc] at h₇
    exact add_left_cancel h₇
  rw [hd] at h₅
  have hsum : x.b + y.a = w.a + w.b := by
    have e := congrArg₂ (HAdd.hAdd (α := Bit)) he h₅
    rw [add_add_add_comm,add_add_add_comm w.b,
        show ∀ q : Bit, q + q = 0 from by decide,
        show ∀ q : Bit, q + q = 0 from by decide, add_zero,add_zero] at e
    exact e.trans (add_comm _ _)
  rw [add_assoc _ w.a,hsum]
  exact (by decide : ∀ a : Bit, a+a=0) _

theorem flip (x y z w : Port)
    (h₁ : x.a = w.a)
    (h₂ : x.b = z.b)
    (h₅ : y.a + y.c = w.a + w.c)
    (h₆ : x.b + x.c = z.b + z.c)
    (h₇ : x.a + x.b + x.c = w.a + w.b + w.c)
    (h₁₁ : y.a + y.b + y.d = z.a + z.b + z.d)
    (h₁₅ : y.a + y.b + y.c + y.d = z.a + z.b + z.c + z.d) :
    (x.a+1)*x.b + y.a*(y.b+1) + (w.a+1)*(w.b+1) =
      x.a*x.b + y.a*y.b + w.a*w.b + 1 := by
  have h := derivative x y z w h₁ h₂ h₅ h₆ h₇ h₁₁ h₁₅
  simp only [add_mul,mul_add,mul_one,one_mul]
  conv_rhs => rw [← add_zero (x.a*x.b), ← h]
  abel

open Finset
theorem cancel {K : Type*} [Fintype K] (f : K → ℤ) (shift : K ≃ K)
    (toggle : ∀ x, f (shift x) = -f x) : ∑ x, f x = 0 := by
  have h := Equiv.sum_comp shift f
  simp_rw [toggle,sum_neg_distrib] at h
  omega

end Toggle
end ReplicaBounds
