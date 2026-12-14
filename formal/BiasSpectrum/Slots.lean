import BiasSpectrum.Fiber

/-! Incidence linearity: keeping the coordinates not containing i fixed,
a partition form is additive in the entire block containing i. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped BigOperators Classical

abbrev Slot (κ : Type*) := {s : Finset κ // s.Nonempty}
variable {κ : Type*} [DecidableEq κ] {A : Type*} [AddCommGroup A]
  {X : κ → Type*} [∀ i, AddCommGroup (X i)]
  {H : Slot κ → Type*} [∀ s, AddCommGroup (H s)]


def input (i : κ) (x y : ∀ i, X i) : ∀ i, X i :=
  fun j => if i = j then y j else x j

def incident (i : κ) (x y : ∀ s, H s) : ∀ s, H s :=
  fun t => if i ∈ t.val then y t else x t

omit [∀ i, AddCommGroup (X i)] in
lemma input_switch (i : κ) : Switch (input (X:=X) i) := by
  intro x y;funext j
  by_cases h : i = j <;> simp [input,h]

omit [∀ s, AddCommGroup (H s)] in
lemma incident_switch (i : κ) : Switch (incident (H:=H) i) := by
  intro x y;funext s
  by_cases h : i ∈ s.val <;> simp [incident,h]

def Atom (s : Slot κ) (F : (∀ i, X i) → A) : Prop :=
  (∀ i ∈ s.val, LinearAt (input i) F) ∧
  (∀ i ∉ s.val, ∀ x y, F (input i x y) = F x)

def Form (P : (∀ s, H s) → A) : Prop :=
  ∀ i : κ, LinearAt (incident i) P

def Realizes (F : ∀ s, (∀ i, X i) → H s) : Prop :=
  ∀ s, Atom s (F s)

def assemble (F : ∀ s, (∀ i, X i) → H s) (x : ∀ i, X i) : ∀ s, H s :=
  fun s => F s x

def assign (F : ∀ s, (∀ i, X i) → H s) (D : Finset (Slot κ))
    (x : (∀ i, X i) × (∀ s, H s)) : ∀ s, H s :=
  fun s => if s ∈ D then x.2 s else F s x.1

def sweep (i : κ) (x y : (∀ i, X i) × (∀ s, H s)) :
    (∀ i, X i) × (∀ s, H s) := (input i x.1 y.1, incident i x.2 y.2)

omit [∀ i, AddCommGroup (X i)] [∀ s, AddCommGroup (H s)] in
lemma sweep_switch (i : κ) : Switch (sweep (X:=X) (H:=H) i) :=
  fun _ _ => Prod.ext (input_switch i _ _) (incident_switch i _ _)

variable {P : (∀ s, H s) → A} {F : ∀ s, (∀ i, X i) → H s}

lemma Form.substitute (hp : Form P) (hf : Realizes F) (i : κ) :
    LinearAt (input i) (fun x => P (assemble F x)) := by
  intro x y z
  let a := fun u => assemble F (input i x u)
  have he : incident i (a y) (a y + a z) = a (y+z) := by
    funext s
    by_cases h : i ∈ s.val
    · exact (if_pos h).trans ((hf s).1 _ h x y z).symm
    · simp only [incident,h,if_false,a,assemble,(hf s).2 _ h]
  have h₁ : incident i (a y) (a y) = a y := by funext;simp [incident]
  have h₂ : incident i (a y) (a z) = a z := by
    funext s
    by_cases h : i ∈ s.val
    · exact if_pos h
    · simp only [incident,h,if_false,a,assemble,(hf s).2 _ h]
  have hh := hp i (a y) (a y) (a z)
  rw [he,h₁,h₂] at hh
  exact hh

lemma Form.assign (hp : Form P) (hf : Realizes F) (D : Finset (Slot κ)) (i : κ) :
    LinearAt (sweep i) (fun x => P (assign F D x)) := by
  intro x y z
  let a := fun u => BiasSpectrum.assign F D (sweep i x u)
  have he : incident i (a y) (a y + a z) = a (y+z) := by
    funext s
    by_cases h : i ∈ s.val <;> by_cases hd : s ∈ D
    · simp [a,BiasSpectrum.assign,incident,sweep,h,hd]
    · simp [a,BiasSpectrum.assign,incident,sweep,h,hd,(hf s).1 _ h _ _ _]
    · simp [a,BiasSpectrum.assign,incident,sweep,h,hd]
    · simp [a,BiasSpectrum.assign,incident,sweep,h,hd,(hf s).2 _ h]
  have h₁ : incident i (a y) (a y) = a y := by funext;simp [incident]
  have h₂ : incident i (a y) (a z) = a z := by
    funext s
    by_cases h : i ∈ s.val <;> by_cases hd : s ∈ D
    · exact if_pos h
    · exact if_pos h
    · simp [a,BiasSpectrum.assign,incident,sweep,h,hd]
    · simp [a,BiasSpectrum.assign,incident,sweep,h,hd,(hf s).2 _ h]
  have hh := hp i (a y) (a y) (a z)
  rw [he,h₁,h₂] at hh
  exact hh

end
end BiasSpectrum
