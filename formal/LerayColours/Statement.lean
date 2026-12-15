import LerayColours.One

/-! Statement using a single ordinary incidence convention and the deletion definition. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

variable {P Q R : Family V} {f g : Co V k} {n m d : ℕ} {a : Arrow V k}

variable [Fintype V]

/-- The reduced cohomology of every induced subcomplex vanishes in dimensions ≥ d.
Our empty face has cardinality zero, so an n-label face has degree n−1 here. -/
def Leray (k : Type*) [Field k] (P : Family V) (d : ℕ) :=
  ∀ (X : Finset V) (n : ℕ), d < n → Van (Arrow.ordinary (k:=k)) (P ∩ box X) n

lemma ordinary_iff : Leray k P d ↔ Regular k P d :=
  ⟨fun h X => Bound.of_one Arrow.ordinary (h X),fun h X => h X Arrow.ordinary⟩

theorem kim_lew_one (h : Lower P) (hr : Leray k P d) :
    Lower (one P) ∧ Leray k (one P) ((d+3)^2 / 4 - 1) :=
  ⟨h.one,ordinary_iff.mpr (leray_one h (ordinary_iff.mp hr)).2⟩

#print axioms kim_lew_one

end LerayColours
