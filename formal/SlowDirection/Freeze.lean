import SlowDirection.Maps

/-! Freezing the starting slope by a preceding word: exact insertion and terminal slope. -/
noncomputable section
namespace SlowDirection
open Finset
open scoped Classical

namespace Map

def next (f : Map) (p : ℝ) : ℝ := f.t + f.d*p
def D (f : Map) (p : ℝ) : ℝ := (f.v + p*f.u)/f.b

theorem D_mul {f g : Map} (hf : f.good) (hg : g.good) (p : ℝ) :
    (f.mul g).D p = f.D p / g.b + g.D (f.next p) := by
  have := hf.2
  have := hg.2
  simp only [mul,D,next,t,d]
  field_simp
  ring

theorem next_mul {f g : Map} (hf : f.good) (hg : g.good) (p : ℝ) :
    (f.mul g).next p = g.next (f.next p) := by
  have := hf.2
  have := hg.2
  simp only [mul,next,t,d]
  field_simp
  ring

theorem freeze {l w g z : Map}
    (hl : l.good) (hw : w.good) (hg : g.good) (hz : z.good)
    (ha : g.a = w.a) (hb : g.b = w.b) (p : ℝ) :
    ((l.mul w).mul z).D p - ((l.mul g).mul z).D p =
      ((w.D l.t - g.D l.t) + (w.t-g.t)*z.u)/z.b +
      l.d*p*(w.u-g.u)/(w.b*z.b) ∧
    ((l.mul w).mul z).next p - ((l.mul g).mul z).next p =
      z.d*(w.t-g.t) := by
  have := hz.2
  have := hw.2
  constructor
  · rw [D_mul (mul_good hl hw) hz,D_mul (mul_good hl hg) hz,D_mul hl hw,
        D_mul hl hg,next_mul hl hw,next_mul hl hg]
    have hd : g.d = w.d := by unfold d; rw [ha,hb]
    simp only [next,D,hd,hb]
    field_simp
    ring
  · rw [next_mul (mul_good hl hw) hz,next_mul (mul_good hl hg) hz,
        next_mul hl hw,next_mul hl hg]
    have hd : g.d = w.d := by unfold d; rw [ha,hb]
    simp only [next,hd]
    ring

end Map

end SlowDirection
