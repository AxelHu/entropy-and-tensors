import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Card

/-! Integral order in the definite quaternion algebra (-3,-5). Coordinates in the basis 1, ω, α, ωα. -/
open Finset
namespace ArithmeticCloud
set_option maxHeartbeats 1200000


@[ext] structure Q where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

namespace Q

def times (p q : Q) : Q :=
    ⟨p.a*q.a - p.b*q.b - p.c*q.b - 2*p.c*q.c + 2*p.c*q.d - 2*p.d*q.d,
     p.a*q.b + p.b*q.a - p.b*q.b + 2*p.c*q.d - p.d*q.b - 2*p.d*q.c,
     p.a*q.c - p.b*q.d + p.c*q.a - p.c*q.b - p.c*q.d + p.d*q.b,
     p.a*q.d + p.b*q.c - p.b*q.d - p.c*q.b + p.d*q.a - p.d*q.d⟩
instance : Mul Q := ⟨times⟩
instance : One Q := ⟨⟨1,0,0,0⟩⟩

theorem mul_def (p q : Q) : p*q = times p q := rfl
theorem one_def : (1 : Q) = ⟨1,0,0,0⟩ := rfl

def bar (p : Q) : Q := ⟨p.a-p.b-p.d, -p.b, -p.c, -p.d⟩
def scale (n : ℤ) (p : Q) : Q := ⟨n*p.a,n*p.b,n*p.c,n*p.d⟩
def N (p : Q) : ℤ :=
  p.a^2 - p.a*p.b - p.a*p.d + p.b^2 + p.b*p.c + 2*p.c^2 - 2*p.c*p.d + 2*p.d^2

def h₀ (p : Q) := 6*p.a-3*p.b-3*p.d
def h₁ (p : Q) := 3*p.b+2*p.c-p.d
def h₂ (p : Q) := -3*p.d
def h₃ (p : Q) := 2*p.c-p.d

theorem ellipsoid (p : Q) :
    h₀ p ^ 2 + 3*h₁ p ^ 2 + 5*h₂ p ^ 2 + 15*h₃ p ^ 2 = 36*N p := by
  unfold h₀ h₁ h₂ h₃ N
  ring

theorem coords_inj {p q : Q} (a : h₀ p = h₀ q) (b : h₁ p = h₁ q)
    (c : h₂ p = h₂ q) (d : h₃ p = h₃ q) : p = q := by
  unfold h₀ h₁ h₂ h₃ at *
  ext <;> omega

@[simp] theorem scale_h₀ (n : ℤ) (p : Q) : h₀ (scale n p) = n * h₀ p := by
  unfold h₀ scale; dsimp; ring
@[simp] theorem scale_h₁ (n : ℤ) (p : Q) : h₁ (scale n p) = n * h₁ p := by
  unfold h₁ scale; dsimp; ring
@[simp] theorem scale_h₂ (n : ℤ) (p : Q) : h₂ (scale n p) = n * h₂ p := by
  unfold h₂ scale; dsimp; ring
@[simp] theorem scale_h₃ (n : ℤ) (p : Q) : h₃ (scale n p) = n * h₃ p := by
  unfold h₃ scale; dsimp; ring

theorem assoc (p q r : Q) : p*q*r = p*(q*r) := by
  ext <;> dsimp [mul_def, times] <;> ring

@[simp] theorem mul_one (p : Q) : p*1 = p := by
  ext <;> dsimp [mul_def, times, one_def] <;> ring

@[simp] theorem one_mul (p : Q) : 1*p = p := by
  ext <;> dsimp [mul_def, times, one_def] <;> ring

theorem bar_mul (p q : Q) : bar (p*q) = bar q * bar p := by
  ext <;> dsimp [bar, mul_def, times] <;> ring

theorem scale_mul (n : ℤ) (p q : Q) : scale n p * q = scale n (p*q) := by
  ext <;> dsimp [scale, mul_def, times] <;> ring

theorem mul_scale (n : ℤ) (p q : Q) : p * scale n q = scale n (p*q) := by
  ext <;> dsimp [scale, mul_def, times] <;> ring

theorem scale_scale (m n : ℤ) (p : Q) : scale m (scale n p) = scale (m*n) p := by
  ext <;> dsimp [scale] <;> ring

theorem scale_inj {n : ℤ} (hn : n ≠ 0) {p q : Q}
    (e : scale n p = scale n q) : p = q := by
  have h := Q.ext_iff.mp e
  dsimp [scale] at h
  exact Q.ext (mul_left_cancel₀ hn h.1) (mul_left_cancel₀ hn h.2.1)
    (mul_left_cancel₀ hn h.2.2.1) (mul_left_cancel₀ hn h.2.2.2)

@[simp] theorem N_one : N 1 = 1 := by decide

@[simp] theorem N_bar (p : Q) : N (bar p) = N p := by
  dsimp [N, bar]; ring

theorem N_scale (n : ℤ) (p : Q) : N (scale n p) = n^2*N p := by
  dsimp [N, scale]; ring

theorem bar_self (p : Q) : bar p * p = scale (N p) 1 := by
  ext <;> dsimp [mul_def, times, bar, scale, N, one_def] <;> ring

theorem self_bar (p : Q) : p * bar p = scale (N p) 1 := by
  ext <;> dsimp [mul_def, times, bar, scale, N, one_def] <;> ring

theorem N_mul (p q : Q) : N (p*q) = N p * N q := by
  have e := bar_self (p*q)
  rw [bar_mul, assoc, ← assoc (bar p), bar_self p, scale_mul, one_mul, mul_scale,
    bar_self q, scale_scale] at e
  have h := congrArg a e.symm
  simpa [scale, one_def] using h

theorem cancel {p q r : Q} (hp : N p ≠ 0) (he : p*q = p*r) : q = r := by
  have e := congrArg (fun x => bar p * x) he
  dsimp only at e
  rw [← assoc, ← assoc, bar_self, scale_mul, scale_mul, one_mul, one_mul] at e
  exact scale_inj hp e

end Q

end ArithmeticCloud
