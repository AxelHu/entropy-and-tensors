import GuardedDuality.Result
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Setoid.Basic

/-! # A finite channel and directly checkable alphabet prices

A role is a partition of the elementary outcomes. Constants and unused
letters do not matter. A budget can be paid by *any* refinement into at
most the stated number of bins, so costs compose by addition.
-/
namespace GuardedDuality.Channel
open scoped Classical
noncomputable section

variable {Ω Γ A B K α β : Type} {q k m : ℕ}

def Pay (q k : ℕ) (r : Setoid Ω) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (f : Ω → A),
    Fintype.card A ≤ q ^ k ∧ ∀ x y, f x = f y → r x y

lemma paid (f : Ω → A) [Fintype A] (h : Fintype.card A ≤ q ^ k) :
    Pay q k (Setoid.ker f) := ⟨A,_,f,h,fun _ _ e => e⟩

lemma scalar [Fintype K] (f : Ω → K) : Pay (Fintype.card K) 1 (Setoid.ker f) :=
  paid f (by simp)

lemma word [Fintype K] (f : Ω → Fin k → K) :
    Pay (Fintype.card K) k (Setoid.ker f) := paid f (by simp)

lemma Pay.relax {r s : Setoid Ω} (h : Pay q k r)
    (a : ∀ x y, r x y → s x y) : Pay q k s := by
  obtain ⟨A,i,f,c,b⟩ := h
  exact ⟨A,i,f,c,fun x y e => a _ _ (b x y e)⟩

lemma Pay.pull {r : Setoid Ω} (h : Pay q k r) (g : Γ → Ω) :
    Pay q k (Setoid.comap g r) := by
  obtain ⟨A,i,f,c,b⟩ := h
  exact ⟨A,i,f ∘ g,c,fun x y e => b (g x) (g y) e⟩

lemma Pay.add {r s : Setoid Ω} (h : Pay q k r) (g : Pay q m s) :
    Pay q (k+m) (r ⊓ s) := by
  obtain ⟨A,_,f,c,b⟩ := h
  obtain ⟨B,_,g,d,a⟩ := g
  refine ⟨A × B,inferInstance,fun x => (f x,g x),?_,fun x y e =>
    ⟨b x y (Prod.mk.inj e).1,a x y (Prod.mk.inj e).2⟩⟩
  rw [Fintype.card_prod,pow_add]
  exact Nat.mul_le_mul c d

lemma Pay.raise {r : Setoid Ω} (h : Pay q k r) (a : 0 < q) (b : k ≤ m) : Pay q m r := by
  obtain ⟨A,i,f,c,t⟩ := h
  exact ⟨A,i,f,c.trans (Nat.pow_le_pow_right a b),t⟩

abbrev Shares (α K Ω : Type) := α → Setoid (K × Ω)
variable {f : Shares α K Ω} {S T : Set α}

def Agree (f : Shares α K Ω) (S : Set α) (x y : K × Ω) : Prop :=
  ∀ i ∈ S, f i x y

lemma Agree.refl (f : Shares α K Ω) (S : Set α) (x : K × Ω) :
    Agree f S x x := fun i _ => (f i).refl x

lemma Agree.sub {x y : K × Ω} (h : Agree f S x y) (s : T ⊆ S) : Agree f T x y :=
  fun i hi => h i (s hi)

def Reads (f : Shares α K Ω) (S : Set α) : Prop :=
  ∀ x y, Agree f S x y → x.1 = y.1

def Hides (f : Shares α K Ω) (S : Set α) : Prop :=
  ∀ d e : K, ∃ π : Equiv.Perm Ω, ∀ x, Agree f S (d,x) (e,π x)

def Perfect (f : Shares α K Ω) : Prop := ∀ S, Reads f S ∨ Hides f S

lemma Reads.more (a : Reads f S) (h : S ⊆ T) : Reads f T :=
  fun x y e => a x y (e.sub h)

lemma Hides.less (a : Hides f S) (h : T ⊆ S) : Hides f T := by
  intro d e
  obtain ⟨π,p⟩ := a d e
  exact ⟨π,fun x => (p x).sub h⟩

lemma incompatible [Nontrivial K] [Nonempty Ω] (a : Reads f S) (b : Hides f S) :
    False := by
  obtain ⟨d,e,h⟩ := exists_pair_ne K
  obtain ⟨x⟩ := ‹Nonempty Ω›
  obtain ⟨π,p⟩ := b d e
  exact h (a (d,x) (e,π x) (p x))

def letter (f : Shares α K Ω) (i : α) (x : K × Ω) : Set (K × Ω) := {y | f i x y}

lemma matching (f : Shares α K Ω) (S : Set α) (x y : K × Ω) :
    matchOn (letter f) S x y ↔ Agree f S x y := by
  constructor
  · intro h i hi
    exact (show y ∈ letter f i x by rw [h i hi]; exact (f i).refl _)
  · intro h i hi
    ext z
    exact ⟨(f i).trans ((f i).symm (h i hi)),(f i).trans (h i hi)⟩

end
end GuardedDuality.Channel
