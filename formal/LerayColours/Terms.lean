import LerayColours.Arrows

/-! Relative augmented cochains and Leray vanishing. Degrees count vertices. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

def Carry (P : Family V) (f : Co V k) := ∀ s, f s ≠ 0 → s ∈ P
def Degree (n : ℕ) (f : Co V k) := ∀ s, f s ≠ 0 → #s = n
def Cycle (a : Arrow V k) (P : Family V) (f : Co V k) := ∀ s ∈ P, a.δ f s = 0
def Fill (a : Arrow V k) (P : Family V) (f : Co V k) :=
  ∃ g : Co V k, Carry P g ∧ ∀ s ∈ P, a.δ g s = f s

def Van (a : Arrow V k) (P : Family V) (n : ℕ) :=
  ∀ f : Co V k, Carry P f → Degree n f → Cycle a P f → Fill a P f

def Bound (k : Type*) [Field k] (P : Family V) (d : ℕ) :=
  ∀ (a : Arrow V k) (n : ℕ), d < n → Van a P n

def box (X : Finset V) : Family V := {s | s ⊆ X}
def Regular (k : Type*) [Field k] (P : Family V) (d : ℕ) :=
  ∀ X : Finset V, Bound k (P ∩ box X) d

def Lower (P : Family V) := ∀ ⦃s t⦄, s ⊆ t → t ∈ P → s ∈ P
def Upper (P : Family V) := ∀ ⦃s t⦄, s ⊆ t → s ∈ P → t ∈ P
def Middle (P : Family V) :=
  ∀ ⦃r s t⦄, r ⊆ s → s ⊆ t → r ∈ P → t ∈ P → s ∈ P
def Initial (P Q : Family V) :=
  P ⊆ Q ∧ ∀ ⦃s t⦄, s ⊆ t → s ∈ Q → t ∈ P → s ∈ P

variable {P Q R : Family V} {f g : Co V k} {n m d : ℕ} {a : Arrow V k}

omit [DecidableEq V]

lemma Carry.out (hf : Carry P f) {s : Finset V} (hs : s ∉ P) : f s = 0 :=
  by_contra fun he => hs (hf _ he)

lemma Carry.mono (hf : Carry P f) (h : P ⊆ Q) : Carry Q f := fun s hs => h (hf s hs)

lemma Degree.miss (hf : Degree n f) {s : Finset V} (hs : #s ≠ n) : f s = 0 :=
  by_contra fun he => hs (hf _ he)

@[simp] lemma mem_box {X s : Finset V} : s ∈ box X ↔ s ⊆ X := Iff.rfl

lemma Upper.middle (h : Upper P) : Middle P := fun _ _ _ e _ hs _ => h e hs
lemma Lower.middle (h : Lower P) : Middle P := fun _ _ _ _ e _ hs => h e hs
lemma Lower.box (X : Finset V) : Lower (box X) := fun _ _ h e => h.trans e
lemma Middle.inter (h : Middle P) (h' : Middle Q) : Middle (P ∩ Q) :=
  fun _ _ _ g e x y => ⟨h g e x.1 y.1,h' g e x.2 y.2⟩
lemma Lower.initial (h : Lower P) (Q : Family V) : Initial (P ∩ Q) Q :=
  ⟨fun _ e => e.2,fun _ _ g e x => ⟨h g x.1,e⟩⟩
lemma Lower.dual (h : Lower P) : Upper Pᶜ := fun _ _ g e x => e (h g x)
lemma Upper.inter (hp : Upper P) (hq : Upper Q) : Upper (P ∩ Q) :=
  fun _ _ g e => ⟨hp g e.1,hq g e.2⟩
lemma Middle.initial (h : Middle Q) (e : Initial P Q) : Middle P :=
  fun _ _ _ g i x y => e.2 i (h g i (e.1 x) (e.1 y)) y
lemma Middle.final (h : Middle Q) (e : Initial P Q) : Middle (Q \ P) :=
  fun _ _ _ g i x y => ⟨h g i x.1 y.1,fun e' => x.2 (e.2 g x.1 e')⟩

end LerayColours
