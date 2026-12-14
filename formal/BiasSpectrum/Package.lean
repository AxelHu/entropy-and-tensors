import BiasSpectrum.Field

/-! All bounded decompositions use a common finite family of labels.
Only proper supports receive fresh nonzero labels. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped BigOperators Classical
open scoped Ordinal

variable {κ A : Type} [DecidableEq κ] [Fintype κ] [AddCommGroup A]
  {N : ℕ} [NeZero N]


namespace Package
open Free

abbrev Alphabet (N r : ℕ) := Fin r → ZMod N × ZMod N

def letters (N r : ℕ) [NeZero N] : Space N where
  obj := Alphabet N r
  ann := ZModModule.char_nsmul_eq_zero N

variable {r : ℕ} {s : Slot κ} {n : κ → ℕ}

def tags (c : Fin r → Cut s) (a b : Fin r → Data N n → ZMod N) :
    Model.Tags N n (Alphabet N r) :=
  fun t x j => (if (c j).left = t then a j x else 0,
    if (c j).right = t then b j x else 0)

def correction (c : Fin r → Cut s) (l : ZMod N →+ A) (v : Slot κ → Alphabet N r) : A :=
  l (∑ j, (v (c j).left j).1 * (v (c j).right j).2)

variable {c : Fin r → Cut s} {a b : Fin r → Data N n → ZMod N}

omit [Fintype κ] [NeZero N] in
lemma select {t u : Slot κ} {f : Data N n → ZMod N} (hf : Atom u f) :
    Atom t (fun x => if u = t then f x else 0) := by
  by_cases h : u = t
  · subst u;simpa
  · simp only [h,if_false]
    exact ⟨fun _ _ _ _ _ => (zero_add _).symm,fun _ _ _ _ => rfl⟩

omit [Fintype κ] [NeZero N] in
lemma realizes (ha : ∀ j, Atom (c j).left (a j)) (hb : ∀ j, Atom (c j).right (b j)) :
    Realizes (H:=fun _ => Alphabet N r) (tags c a b) := by
  intro t
  have h := fun j => (select (t:=t) (ha j)).pair (select (t:=t) (hb j))
  exact ⟨fun i hi x y z => funext (fun j => (h j).1 i hi x y z),
    fun i hi x y => funext (fun j => (h j).2 i hi x y)⟩

omit [Fintype κ] [NeZero N] in
lemma high (t : Slot κ) (ht : s.val.card ≤ t.val.card) (x : Data N n) :
    tags c a b t x = 0 := by
  funext j
  have hl : (c j).left ≠ t := fun e => ((c j).short.1.not_ge (e.symm ▸ ht))
  have hr : (c j).right ≠ t := fun e => ((c j).short.2.not_ge (e.symm ▸ ht))
  simp [tags,hl,hr]

omit [Fintype κ] [NeZero N] in
lemma compatible (c : Fin r → Cut s) (l : ZMod N →+ A) :
    Respect (J:=fun _ => Alphabet N r) s (correction c l) := by
  constructor
  · intro i hi x y z
    unfold correction
    rw [←map_add,←Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have hh := hi
    rw [←(c j).covers,Finset.mem_union] at hh
    rcases hh with h|h
    · have hn := Finset.disjoint_left.mp (c j).disjoint h
      simp [incident,h,hn,add_mul]
    · have hn := Finset.disjoint_right.mp (c j).disjoint h
      simp [incident,h,hn,mul_add]
  · intro i hi x y
    unfold correction
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [←(c j).covers,Finset.mem_union,not_or] at hi
    simp [incident,hi.1,hi.2]

end Package
open Package

lemma Model.local_of_field (h : FieldInverse κ) (M : Model κ A N) : M.LocalInverse := by
  intro s hs ψ hψ ε hε
  obtain ⟨L,r,l,hL,h⟩ := prime_correction h s hs (M.H s) ψ hψ ε hε
  refine ⟨letters N r,?_⟩
  intro n F hf hb
  obtain ⟨c,a,b,ha,hb,he⟩ := h n (F s) (hf.1 s) hb
  refine ⟨L,tags c a b,correction c l,hL,realizes ha hb,compatible c l,high,?_⟩
  intro x
  simpa only [correction,assemble,tags,if_true] using he x

theorem field_steps (h : FieldInverse κ) (M : Model κ A N) : M.Step :=
  M.step_of_inverse (M.local_of_field h)

#print axioms field_steps

end
end BiasSpectrum
