import BiasSpectrum.FreeInputs
import BiasSpectrum.Package

/-! The true spectrum of k-linear maps agrees with the model for
the identity on the full slot. This is independent of the chosen
positive common exponent of the target. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped BigOperators Classical
open scoped Ordinal

variable {κ A : Type} [DecidableEq κ] [Fintype κ] [AddCommGroup A]
  {N : ℕ} [NeZero N]


structure Alphabet where
  obj : Type
  [group : AddCommGroup obj]
  [finite : Fintype obj]

attribute [instance] Alphabet.group Alphabet.finite

def genuine (κ A : Type) [DecidableEq κ] [Fintype κ] [AddCommGroup A] : Set (Law A) :=
  {μ | ∃ (X : κ → Alphabet) (f : (∀ i, (X i).obj) → A),
    (∀ i, LinearAt (input i) f) ∧ law f = μ}

def laws (κ A : Type) [DecidableEq κ] [Fintype κ] [AddCommGroup A] : Set (Law A) :=
  closure (genuine κ A)

lemma mem_genuine {X : κ → Type} [∀ i, AddCommGroup (X i)] [∀ i, Fintype (X i)]
    {f : (∀ i, X i) → A} (hf : ∀ i, LinearAt (input i) f) : law f ∈ genuine κ A :=
  ⟨fun i => {obj:=X i},f,hf,rfl⟩

lemma Model.actual_genuine (M : Model κ A N) : M.actual ⊆ genuine κ A := by
  rintro _ ⟨n,F,hf,rfl⟩
  exact mem_genuine (M.linear.substitute hf.1)

def full (κ : Type) [Fintype κ] [Nonempty κ] : Slot κ := ⟨Finset.univ,Finset.univ_nonempty⟩

variable [Nonempty κ]

lemma full_atom {X : κ → Type} [∀ i, AddCommGroup (X i)]
    {f : (∀ i, X i) → A} (hf : ∀ i, LinearAt (input i) f) : Atom (full κ) f :=
  ⟨fun i _ => hf i,fun _ h => (h (Finset.mem_univ _)).elim⟩

namespace Base

def group (A : Type) [AddCommGroup A] (t : Slot κ) : AddSubgroup A :=
  if t = full κ then ⊤ else ⊥

variable [Fintype A] (κ) (ann : ∀ a : A, N • a = 0)

def entry : Model κ A N where
  H := fun t => {obj := group A t, ann := fun a => Subtype.ext (ann a.val)}
  P := fun x => (x (full κ)).val
  linear := by
    intro i x y z
    simp only [incident,show i ∈ (full κ).val from Finset.mem_univ _,if_true]
    rfl

omit [NeZero N] in
lemma faithful : (entry κ ann).Faithful := by
  intro s hs
  have e : s = full κ := Subtype.ext hs
  subst s
  refine ⟨(group A (full κ)).subtype,Subtype.val_injective,?_⟩
  change ∀ (x : ∀ t : Slot κ, group A t) (z : group A (full κ)),
    ((x + Pi.single (full κ) z : ∀ t, group A t) (full κ)).val = (x (full κ)).val + z.val
  intro x z
  simp

variable {κ}

def allSlots {n : κ → ℕ} (f : Free.Data N n → A) : (entry κ ann).Atoms n :=
  fun t x => ⟨if t = full κ then f x else 0,by
    by_cases h : t = full κ <;> simp [h,group]⟩

omit [NeZero N] in
lemma all_linear {n : κ → ℕ} {f : Free.Data N n → A} (hf : Atom (full κ) f) :
    Realizes (allSlots ann f) := by
  intro t
  by_cases e : t = full κ
  · subst t
    constructor
    · intro i hi x y z
      apply Subtype.ext
      simp only [allSlots,if_true]
      exact hf.1 i hi _ _ _
    · intro i hi x y
      exact (hi (Finset.mem_univ _)).elim
  · have hz : ∀ x, allSlots ann f t x = 0 := fun x => Subtype.ext (if_neg e)
    simp only [Atom,LinearAt,hz,zero_add]
    simp

lemma all_tested (hk : 2 ≤ Fintype.card κ) {n : κ → ℕ} {f : Free.Data N n → A}
    (hf : Atom (full κ) f) : (entry κ ann).tested (allSlots ann f) := by
  have hh := all_linear ann hf
  refine ⟨hh,?_⟩
  intro t ht
  apply (hh t).test_image ht
  intro a
  have e : t ≠ full κ := by
    rintro rfl
    simp [full] at ht
    omega
  have ha : a.val = 0 := by
    have hp : a.val ∈ group A t := a.property
    simpa [group,e] using hp
  exact ⟨0,Subtype.ext ((if_neg e).trans ha.symm)⟩

theorem exact_entry (hk : 2 ≤ Fintype.card κ) :
    (entry κ ann).actual = genuine κ A := by
  refine Subset.antisymm (Model.actual_genuine _) ?_
  rintro _ ⟨X,f,hf,rfl⟩
  obtain ⟨n,v,hv,he⟩ := Free.free_inputs ann (full_atom hf)
  refine ⟨n,allSlots ann v,all_tested ann hk hv,?_⟩
  have e : (fun x => (entry κ ann).P (assemble (allSlots ann v) x)) = v := by
    funext x
    exact if_pos rfl
  exact (congrArg law e).trans he

end Base
#print axioms Base.exact_entry

end
end BiasSpectrum
