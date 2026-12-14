import ReplicaBounds.Rank
import Mathlib.Tactic.Ring

/-!
An isolating Walsh row bundle. Even when other coordinates collide,
one isolated nonzero form contributes exactly half the bundle size
to its own bit-count and zero to every other bit-count. Low-degree
phase terms are killed modulo four if the bundle size is divisible by 8.
-/
namespace ReplicaBounds
namespace Walsh
open Finset
variable {E : Type*} [AddCommGroup E] [Fintype E]

def u (x : Bit) : ℤ := if x = 0 then 0 else 1
def sign (x : Bit) : ℤ := 1 - 2 * u x

theorem sign_add : ∀ x y, sign (x+y) = sign x * sign y := by decide
theorem sign_sq : ∀ x, sign x * sign x = 1 := by decide

theorem vanishes (f : E →+ Bit) (h : f ≠ 0) : ∑ x, sign (f x) = 0 := by
  have : ∃ x, f x ≠ 0 := by
    by_contra! q; exact h (AddMonoidHom.ext q)
  obtain ⟨a,ha⟩ := this
  have e := Equiv.sum_comp (Equiv.addLeft a) (fun x => sign (f x))
  change ∑ x, sign (f (a+x)) = ∑ x, sign (f x) at e
  simp_rw [map_add,sign_add,← mul_sum,show sign (f a) = -1 by simp [sign,u,ha]] at e
  omega

theorem orth (f g : E →+ Bit) (h : f ≠ g) :
    ∑ x, sign (f x) * sign (g x) = 0 := by
  have e : f+g ≠ 0 := by
    intro eq
    apply h; ext x
    exact (by decide : ∀ a b : Bit, a+b=0 → a=b) _ _ (DFunLike.congr_fun eq x)
  simpa [sign_add] using vanishes (f+g) e

theorem isolate (f g : E →+ Bit) (hf : f ≠ 0) (h : f ≠ g) :
    ∑ x, -sign (f x) * u (g x) = 0 := by
  have e := orth f g h
  have p (x : E) : sign (f x) * sign (g x) =
      sign (f x) + 2 * (-sign (f x) * u (g x)) := by unfold sign; ring
  simp_rw [p,sum_add_distrib,← mul_sum,vanishes f hf] at e
  omega

theorem recover (f : E →+ Bit) (hf : f ≠ 0) :
    2 * (∑ x, -sign (f x) * u (f x)) = Fintype.card E := by
  have p : ∀ a : Bit, 2 * (-sign a * u a) = 1 - sign a := by decide
  rw [mul_sum]; simp_rw [p,sum_sub_distrib,vanishes f hf]
  simp

theorem linear (f g : E →+ Bit) (hf : f ≠ 0) (he : 8 ∣ Fintype.card E) :
    (4:ℤ) ∣ ∑ x, -sign (f x) * u (g x) := by
  by_cases e : f = g
  · subst g; have h := recover f hf; omega
  · rw [isolate f g hf e]; exact dvd_zero _

theorem quadratic (f g k : E →+ Bit) (hf : f ≠ 0) (he : 8 ∣ Fintype.card E) :
    (4:ℤ) ∣ ∑ x, -sign (f x) * (2 * u (g x) * u (k x)) := by
  have p : ∀ a b : Bit, 2*u a*u b = u a + u b - u (a+b) := by decide
  simp_rw [p,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  exact dvd_sub (dvd_add (linear f g hf he) (linear f k hf he)) (linear f (g+k) hf he)

end Walsh
end ReplicaBounds
