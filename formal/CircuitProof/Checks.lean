import CircuitProof.Balance

/-! The reduction uses forms whose coefficient matrix consists of
two-slot equality checks and six-slot parity checks. -/
open MarkedComplexity MarkedComplexity.Deduction
open Finset
namespace CircuitProof.Colouring
noncomputable section
open scoped Classical
variable {V E : Type} [Fintype V] [Fintype E]


section Matrix
variable {A J : Type} [Fintype A] [Fintype J] (t : A → J → F)

def read (j : J) (x : A → F) : F := ∑ a, x a * t a j

omit [Fintype J] in
lemma read_point (j : J) (a : A) : read t j (point a) = t a j := by
  simp [read,point]

def flag (S : Set J) (j : J) : F := if j ∈ S then 1 else 0

def check (S : Set J) (v : J → F) : F := ∑ j, flag S j * v j

lemma check_iff (S : Set J) : Rel (read t) S ↔ ∀ a, check S (t a) = 0 := by
  constructor
  · intro h a
    have e := h (point a)
    simp only [read_point] at e
    simpa [check,flag] using e
  · intro h x
    calc
      _ = ∑ j, ∑ a, x a * (flag S j * t a j) := by
        apply sum_congr rfl
        intro j _
        by_cases hj : j ∈ S <;> simp [hj,flag,read]
      _ = ∑ a, x a * check S (t a) := by
        rw [sum_comm]
        simp only [check,mul_sum]
      _ = 0 := by simp [h]

lemma check_add (S : Set J) (v w : J → F) :
    check S (v+w) = check S v + check S w := by
  simp [check,mul_add,sum_add_distrib]

lemma check_point (S : Set J) (j : J) : check S (point j) = flag S j := by
  simp [check,point]

omit [Fintype J] in
lemma flag_eq (S : Set J) (i j : J) : flag S i + flag S j = 0 ↔ (i ∈ S ↔ j ∈ S) := by
  by_cases u : i ∈ S <;> by_cases w : j ∈ S <;> simp [flag,u,w,add_self]
end Matrix

abbrev Palette := Fin 3
abbrev Colour := Option Palette
abbrev Tag := Option Colour
abbrev Node (V E : Type) := (V ⊕ E) ⊕ Palette
abbrev Site (V E : Type) := Node V E × Tag
abbrev Row (V E : Type) := E ⊕ (Node V E × Tag × Tag)

def vt (v : V) : Node V E := .inl (.inl v)
def ed (e : E) : Node V E := .inl (.inr e)
def anc (a : Palette) : Node V E := .inr a

def core (i : Node V E) : Site V E := (i,none)

/-- The forbidden colour at a site. The five sites above a vertex or
edge all forbid 'none'. Those above anchor c jointly forbid everything
except 'some c'. -/
def forbidden (j : Site V E) : Colour :=
  match j.1 with
  | .inl _ => none
  | .inr c => if j.2 = some (some c) then none else j.2.join

def rows (l r : E → V) : Row V E → Site V E → F
  | .inl e =>
    point (core (vt (l e))) + point (core (vt (r e))) + point (core (ed e)) +
    point (core (anc 0)) + point (core (anc 1)) + point (core (anc 2))
  | .inr (i,a,b) => point (i,a) + point (i,b)

def Six (h : Node V E → F) (l r : E → V) (e : E) : Prop :=
  h (vt (l e)) + h (vt (r e)) + h (ed e) + h (anc 0) + h (anc 1) + h (anc 2) = 0

variable {l r : E → V}

lemma rows_iff (S : Set (Site V E)) : Rel (read (rows l r)) S ↔
    (∀ i a b, (i,a) ∈ S ↔ (i,b) ∈ S) ∧ ∀ e, Six (flag S ∘ core) l r e := by
  rw [check_iff]
  constructor
  · intro h
    refine ⟨fun i a b ↦ ?_,fun e ↦ ?_⟩
    · simpa only [rows,check_add,check_point,flag_eq] using h (.inr (i,a,b))
    · simpa only [rows,check_add,check_point] using h (.inl e)
  · rintro ⟨u,w⟩ (e|⟨i,a,b⟩)
    · simpa only [rows,check_add,check_point] using w e
    · simpa only [rows,check_add,check_point,flag_eq] using u i a b

end
end CircuitProof.Colouring
