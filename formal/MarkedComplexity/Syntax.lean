import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators

/-! A relaxation of Manners' Definition 2.1.17: forget the step count, allow
arbitrary set maps in morphisms, and keep the tracking information as a relation. -/
namespace MarkedComplexity.Deduction
open Finset
noncomputable section
open scoped Classical

structure Datum where
  X : Type
  I : Type
  [finite : Fintype I]
  W : I → Type
  r : ∀ i, X → W i

attribute [instance] Datum.finite

abbrev Track (D E : Datum) := E.I → D.I → Bool → Prop

structure Morph (D E : Datum) (γ : Track D E) where
  α : D.I → Option E.I
  θ : E.X → D.X
  σ : ∀ j i, E.W j → D.W i
  hit : ∀ i j, α i = some j → ∀ x, D.r i (θ x) = σ j i (E.r j x)
  sink : ∀ i, α i = none → ∀ x y, D.r i (θ x) = D.r i (θ y)
  respect : ∀ j i p, γ j i p → p = false ∧ α i = some j ∧
    (∀ k, α k = some j → k = i) ∧
    (∃ e : E.W j = D.W i, σ j i = cast e)

def join (D : Datum) (S : Set D.I) : Datum where
  X := {x : D.X × D.X // ∀ i ∈ S, D.r i x.1 = D.r i x.2}
  I := Bool × {i : D.I // i ∉ S}
  W j := D.W j.2.val
  r j x := D.r j.2.val (if j.1 then x.val.2 else x.val.1)

def tags (D : Datum) (S : Set D.I) : Track D (join D S) :=
  fun j i p ↦ i = j.2.val ∧ p = j.1

def comp {D E H : Datum} (γ : Track D E) (δ : Track E H) : Track D H :=
  fun k i p ↦ ∃ j a b, γ j i a ∧ δ k j b ∧ p = Bool.xor a b

inductive Proves : ∀ {D E : Datum}, Track D E → Prop where
  | morph {D E : Datum} {γ : Track D E} (h : Morph D E γ) : Proves γ
  | cs (D : Datum) (S : Set D.I) : Proves (tags D S)
  | trans {D E H : Datum} {γ : Track D E} {δ : Track E H}
      (g : Proves γ) (d : Proves δ) : Proves (comp γ δ)
  | forget {D E : Datum} {γ δ : Track D E} (g : Proves γ)
      (h : ∀ j i p, δ j i p → γ j i p) : Proves δ

variable {A : Type} [AddCommGroup A] {n : ℕ} {D E H : Datum}

abbrev Test (D : Datum) (n : ℕ) (A : Type) := ∀ i, (Fin n → D.W i) → A

def Exact (D : Datum) (f : Test D n A) : Prop :=
  ∀ x y : Fin n → D.X, ∑ i, f i (D.r i ∘ x) = ∑ i, f i (D.r i ∘ y)

def sgn (p : Bool) (a : A) : A := if p then -a else a

def Match {U V : Type} (p : Bool) (f : (Fin n → U) → A) (g : (Fin n → V) → A) : Prop :=
  ∃ e : V = U, ∀ y, g y = sgn p (f (cast e ∘ y))

lemma match_trans {U V Z : Type} {p q : Bool}
    {f : (Fin n → U) → A} {g : (Fin n → V) → A} {h : (Fin n → Z) → A}
    (a : Match p f g) (b : Match q g h) : Match (Bool.xor p q) f h := by
  obtain ⟨rfl,ha⟩ := a
  obtain ⟨rfl,hb⟩ := b
  refine ⟨rfl, fun y ↦ ?_⟩
  cases p <;> cases q <;> simp [sgn, hb, ha, Function.comp_def]

def Sound (γ : Track D E) (n : ℕ) (A : Type) [AddCommGroup A] : Prop :=
  ∀ f : Test D n A, Exact D f → ∃ g : Test E n A, Exact E g ∧
    ∀ j i p, γ j i p → Match p (f i) (g j)

end
end MarkedComplexity.Deduction
