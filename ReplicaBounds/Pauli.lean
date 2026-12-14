import ReplicaBounds.Quadric

/-!
One-site Pauli contraction calculus, in exact phase exponents mod 4.
A word (x,z,k) denotes i^k X^x Z^z. Nothing here is floating point.
-/
namespace ReplicaBounds.Pauli
open Trade

abbrev Axis := Bit × Bit

structure Word where
  x : Bit
  z : Bit
  k : ZMod 4
deriving DecidableEq

def op (a : Axis) : Word := ⟨a.1,a.2,digit (a.1*a.2)⟩
def mul (a b : Word) : Word := ⟨a.x+b.x,a.z+b.z,a.k+b.k+dbl (a.z*b.x)⟩

/-- Phase acting on the input computational bit t. -/
def act (a : Word) (t : Bit) : ZMod 4 := a.k + dbl (a.z*t)

theorem multiply (a b : Word) (t : Bit) :
    act (mul a b) t = act b t + act a (t+b.x) := by
  have e : ∀ x y z w : Bit,
      dbl (x*y) + dbl ((x+z)*w) = dbl (z*w) + dbl (x*(w+y)) := by decide
  unfold act mul
  simp only
  rw [add_assoc,e]
  abel

theorem trace_pair : ∀ a b : Axis,
    if a = b then mul (op a) (op b) = ⟨0,0,0⟩
    else (mul (op a) (op b)).x ≠ 0 ∨ (mul (op a) (op b)).z ≠ 0 := by decide

theorem alternating : ∀ a b : Axis,
    mul (mul (op a) (op b)) (mul (op a) (op b)) =
    ⟨0,0, if a = 0 ∨ b = 0 ∨ a=b then 0 else 2⟩ := by decide

theorem zz_filter : ∀ x y : Bit,
    act (op (0,1)) x + act (op (0,1)) y = if x = y then 0 else 2 := by decide

end ReplicaBounds.Pauli
