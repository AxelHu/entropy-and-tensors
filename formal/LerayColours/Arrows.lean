import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-! Incidence signs on the Boolean lattice. We use cardinality grading, including the empty face. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

abbrev Family (V : Type*) := Set (Finset V)
abbrev Co (V k : Type*) := Finset V → k

structure Arrow (V k : Type*) [DecidableEq V] [Field k] where
  c : Finset V → V → k
  nz : ∀ s x, x ∈ s → c s x ≠ 0
  skew : ∀ s x y, x ∈ s → y ∈ s → x ≠ y →
    c s x * c (s.erase x) y = -(c s y * c (s.erase y) x)

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

namespace Arrow

def δ (a : Arrow V k) (f : Co V k) : Co V k :=
  fun s => ∑ x ∈ s, a.c s x * f (s.erase x)

lemma sub (a : Arrow V k) (f g : Co V k) (s : Finset V) :
    a.δ (f - g) s = a.δ f s - a.δ g s := by
  simp [δ,mul_sub,sum_sub_distrib]

lemma add (a : Arrow V k) (f g : Co V k) (s : Finset V) :
    a.δ (f + g) s = a.δ f s + a.δ g s := by
  simp [δ,mul_add,sum_add_distrib]

lemma agree (a : Arrow V k) {f g : Co V k} {s : Finset V}
    (h : ∀ x ∈ s, f (s.erase x) = g (s.erase x)) : a.δ f s = a.δ g s := by
  apply sum_congr rfl
  intro x hx
  rw [h _ hx]

lemma vac (a : Arrow V k) {f : Co V k} {s : Finset V}
    (h : ∀ x ∈ s, f (s.erase x) = 0) : a.δ f s = 0 := by
  apply sum_eq_zero
  intro x hx
  rw [h _ hx,mul_zero]

lemma single (a : Arrow V k) {f : Co V k} {s : Finset V} {x : V} (hx : x ∈ s)
    (h : ∀ y ∈ s, y ≠ x → f (s.erase y) = 0) : a.δ f s = a.c s x * f (s.erase x) := by
  apply sum_eq_single_of_mem x hx
  intro y hy hn
  rw [h _ hy hn,mul_zero]

end Arrow

end LerayColours
