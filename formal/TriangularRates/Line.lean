import TriangularRates.Group

/-! A fixed one-dimensional horizontal variation makes ordered products additive in log coordinates. -/
noncomputable section
namespace TriangularRates
open Finset
open scoped Classical

namespace G

def ray (a d : ℝ) (p : G) : Prop := p.x*d = p.t*a

theorem ray_transport (a d : ℝ) (s p : G) :
    ray a d (transport s p) ↔ ray a d p := by
  simp [ray,transport]

theorem ray_prod (a d : ℝ) (l : List G)
    (h : ∀ p ∈ l, ray a d p) : ray a d l.prod := by
  induction l with
  | nil => simp [ray]
  | cons p l ih =>
    simp only [List.forall_mem_cons] at h
    rw [List.prod_cons]
    simp only [ray,x_mul,t_mul,add_mul]
    exact congrArg₂ (· + ·) h.1 (ih h.2)

theorem ray_cross {a d : ℝ} {p q : G} (hn : a ≠ 0 ∨ d ≠ 0)
    (hp : ray a d p) (hq : ray a d q) :
    p.t*q.x-p.x*q.t = 0 := by
  unfold ray at *
  rcases hn with ha|hd
  · apply (mul_eq_zero.mp (show a*(p.t*q.x-p.x*q.t) = 0 by
      linear_combination -q.x*hp + p.x*hq)).resolve_left ha
  · apply (mul_eq_zero.mp (show d*(p.t*q.x-p.x*q.t) = 0 by
      linear_combination -q.t*hp + p.t*hq)).resolve_left hd

theorem ray_correct {a d : ℝ} (l : List (G × G))
    (h : ∀ p ∈ l, ray a d p.2) : ∀ e ∈ corrections l, ray a d e := by
  induction l with
  | nil => simp [corrections]
  | cons p l ih =>
    simp only [List.forall_mem_cons] at h
    rw [corrections,List.forall_mem_cons,ray_transport]
    exact ⟨h.1,ih h.2⟩

def shift (v e : G) := e.z+(v.t*e.x-v.x*e.t)/2

lemma ray_shift {a d : ℝ} (hn : a ≠ 0 ∨ d ≠ 0)
    (v : G) (l : List G) (h : ∀ p ∈ l, ray a d p) :
    shift v l.prod = (l.map (shift v)).sum := by
  induction l with
  | nil => simp [shift,z]
  | cons p l ih =>
    simp only [List.forall_mem_cons] at h
    rw [List.prod_cons,List.map_cons,List.sum_cons,← ih h.2]
    simp only [shift,z_mul,x_mul,t_mul,ray_cross hn h.1 (ray_prod a d l h.2)]
    ring

/-- Cross terms between varying letters vanish. Each displayed summand
depends only on the variation at that site and the fixed references. -/
theorem one_dimensional {a d : ℝ} (hn : a ≠ 0 ∨ d ≠ 0)
    (l : List (G × G)) (h : ∀ p ∈ l, ray a d p.2) :
    (changed l).z = (reference l).z +
      ((corrections l).map (shift (reference l))).sum := by
  rw [simultaneous, z_mul, ← ray_shift hn _ _ (ray_correct l h)]
  unfold shift
  ring

end G

end TriangularRates
