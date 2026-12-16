import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr

/-! Triangular maps and the normalized displacement on a fixed slope cell. -/
noncomputable section
namespace SlowDirection
open Finset
open scoped Classical

structure Map where
  a : ℝ
  b : ℝ
  c : ℝ
  u : ℝ
  v : ℝ

namespace Map

def eval (f : Map) (p : ℝ × ℝ) : ℝ × ℝ :=
  (f.a*p.1+f.u, f.b*p.2+f.c*p.1+f.v)

def mul (f g : Map) : Map :=
  ⟨f.a*g.a,f.b*g.b,f.c*g.a+f.b*g.c,f.a*g.u+f.u,f.b*g.v+f.c*g.u+f.v⟩

def good (f : Map) := f.a ≠ 0 ∧ f.b ≠ 0
def d (f : Map) := f.a / f.b
def t (f : Map) := f.c / f.b
def C (f : Map) := f.c / f.a
def T (f : Map) : ℝ := ⌊f.t⌋
def A (f : Map) := f.u / f.a
def B (f : Map) := f.v / f.b - f.T*f.A

theorem mul_eval (f g : Map) (p : ℝ × ℝ) :
    (f.mul g).eval p = f.eval (g.eval p) := by
  ext <;> simp only [eval,mul] <;> ring

theorem mul_good {f g : Map} (hf : f.good) (hg : g.good) :
    (f.mul g).good :=
  ⟨mul_ne_zero hf.1 hg.1, mul_ne_zero hf.2 hg.2⟩

theorem t_mul {f g : Map} (hf : f.good) (hg : g.good) :
    (f.mul g).t = g.t + g.d*f.t := by
  have := hf.2
  have := hg.2
  unfold t mul d
  dsimp only
  field_simp
  ring

theorem A_mul {f g : Map} (hf : f.good) (hg : g.good) :
    (f.mul g).A = f.A / g.a + g.A := by
  have := hf.1
  have := hg.1
  unfold A mul
  dsimp only
  field_simp
  ring

theorem B_mul {f g : Map} (hf : f.good) (hg : g.good) :
    (f.mul g).B = f.B / g.b + (g.d*f.T - (f.mul g).T)*f.A/g.a +
      g.B + (g.T + g.d*f.t - (f.mul g).T)*g.A := by
  have := hf.1
  have := hf.2
  have := hg.1
  have := hg.2
  unfold B
  rw [A_mul hf hg]
  unfold d A t mul
  dsimp only
  field_simp
  ring

def step (U V Q : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1+U,p.2+V+Q*p.1)

theorem local_step {f g : Map} (hf : f.good)
    (ha : g.a = f.a) (hb : g.b = f.b) (hT : g.T = f.T)
    (p : ℝ × ℝ) :
    g.eval p =
      f.eval (step (g.A-f.A) (g.B-f.B-(f.t-f.T)*(g.A-f.A)) (g.t-f.t) p) := by
  have := hf.1
  have := hf.2
  ext <;> simp only [eval,step,B,A,t,ha,hb,hT] <;> field_simp <;> ring

theorem transport {f : Map} (hf : f.good) (ξ ω τ l : ℝ) (p : ℝ × ℝ) :
    step ξ (ω-l*ξ) τ (f.eval p) =
      f.eval (step (ξ/f.a) ((ω-l*ξ+τ*f.u-f.C*ξ)/f.b) (f.d*τ) p) := by
  have := hf.1
  have := hf.2
  ext <;> simp only [eval,step,C,d] <;> field_simp <;> ring

end Map

end SlowDirection
