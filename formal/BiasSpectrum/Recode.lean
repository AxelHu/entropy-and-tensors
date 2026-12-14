import BiasSpectrum.Labels

/-! An exact recoding, including restricting any enlarged singleton
alphabet to its actual image. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped BigOperators Classical
open scoped Ordinal

variable {κ A : Type} [DecidableEq κ] [Fintype κ] [AddCommGroup A]
  {N : ℕ} [NeZero N]

namespace Model
variable (M : Model κ A N) {V : Type} [AddCommGroup V] [Fintype V]

variable {M} {s : Slot κ} {n : κ → ℕ}

abbrev Tags (N : ℕ) (n : κ → ℕ) (V : Type) := Slot κ → (∀ i, Source N n i) → V

def raw (F : M.Atoms n) (D : Tags N n V) (G : (Slot κ → V) → (M.H s).obj)
    (t : Slot κ) (x : ∀ i, Source N n i) :=
  (F t x - (Pi.single s (G (assemble (H:=fun _ => V) D x)) : ∀ u, (M.H u).obj) t,D t x)

variable {F : M.Atoms n} {D : Tags N n V} {G : (Slot κ → V) → (M.H s).obj}

omit [Fintype κ] [Fintype V] [NeZero N] in
lemma raw_atom (hf : Realizes F) (hd : Realizes (H:=fun _ => V) D)
    (hg : Respect (J:=fun _ => V) s G) (t : Slot κ) :
    Atom t (raw F D G t) := by
  by_cases h : t = s
  · subst t
    unfold raw
    simp only [Pi.single_eq_same]
    exact ((hf s).sub (hg.substitute hd)).pair (hd s)
  · unfold raw
    simp only [Pi.single_eq_of_ne h,sub_zero]
    exact (hf t).pair (hd t)

omit [Fintype V] [NeZero N] in
lemma envelopes (hf : Realizes F) (hd : Realizes (H:=fun _ => V) D)
    (hg : Respect (J:=fun _ => V) s G) (hs : 2 ≤ s.val.card)
    (L : AddSubgroup (M.H s).obj) (hz : ∀ t, s.val.card ≤ t.val.card → ∀ x, D t x = 0)
    (hl : ∀ x, F s x - G (assemble (H:=fun _ => V) D x) ∈ L) :
    ∃ E : M.Environment V, E s = L.prod ⊥ ∧
      (∀ t, s ≠ t → s.val.card ≤ t.val.card → E t = AddSubgroup.prod ⊤ ⊥) ∧
      (∀ t x, raw F D G t x ∈ E t) ∧
      (∀ t, t.val.card = 1 → ∀ a ∈ E t, ∃ x, raw F D G t x = a) := by
  have h : ∀ t : Slot κ, ∃ R : AddSubgroup ((M.H t).obj × V),
      (s = t → (show M.Environment V from fun u =>
        if e : s = u then e ▸ L.prod (⊥ : AddSubgroup V) else ⊤) t = R) ∧
      (s ≠ t → s.val.card ≤ t.val.card → R = AddSubgroup.prod ⊤ ⊥) ∧
      (∀ x, raw F D G t x ∈ R) ∧
      (t.val.card = 1 → ∀ a ∈ R, ∃ x, raw F D G t x = a) := by
    intro t
    by_cases e : s = t
    · subst t
      refine ⟨L.prod ⊥,by simp,fun h => (h rfl).elim,?_,by omega⟩
      intro x
      exact ⟨by simpa only [raw,Pi.single_eq_same] using hl x,hz s le_rfl x⟩
    by_cases ht : s.val.card ≤ t.val.card
    · exact ⟨AddSubgroup.prod ⊤ ⊥,fun h => (e h).elim,fun _ _ => rfl,
        fun x => ⟨AddSubgroup.mem_top _,hz t ht x⟩,by omega⟩
    by_cases h₁ : t.val.card = 1
    · let f := packHom (raw F D G t) ((raw_atom hf hd hg t).singleton h₁)
      exact ⟨f.range,fun h => (e h).elim,fun _ h => (ht h).elim,
        fun x => ⟨x,rfl⟩,fun _ _ ha => ha⟩
    exact ⟨⊤,fun h => (e h).elim,fun _ h => (ht h).elim,
      fun _ => AddSubgroup.mem_top _,fun h => (h₁ h).elim⟩
  choose E he hh hmem hon using h
  exact ⟨E,by simpa using (he s rfl).symm,hh,hmem,hon⟩

lemma recode (hf : Realizes F) (hd : Realizes (H:=fun _ => V) D)
    (hg : Respect (J:=fun _ => V) s G) (hs : 2 ≤ s.val.card)
    (L : AddSubgroup (M.H s).obj) (hz : ∀ t, s.val.card ≤ t.val.card → ∀ x, D t x = 0)
    (hl : ∀ x, F s x - G (assemble (H:=fun _ => V) D x) ∈ L)
    (hv : ∀ v : V, N • v = 0) (hL : primeLength (Fintype.card L) < M.cost s) :
    ∃ E : M.Environment V, M.Smaller (enlarged E hv hg) ∧
        M.output F ∈ (enlarged E hv hg).actual := by
  obtain ⟨E,he,ht,hmem,hon⟩ := envelopes hf hd hg hs L hz hl
  let M' := enlarged E hv hg
  let F' : M'.Atoms n := fun t x => ⟨raw F D G t x,hmem t x⟩
  have hf' : Realizes F' := by
    intro t
    have hh := raw_atom hf hd hg t
    exact ⟨fun i hi x y z => Subtype.ext (hh.1 _ hi x y z),
      fun i hi x y => Subtype.ext (hh.2 _ hi x y)⟩
  refine ⟨E,⟨reduced_cost E hv hg hs L hL he ht,reduced_faithful E hv hg L he ht⟩,
    n,F',⟨hf',?_⟩,?_⟩
  · intro t h₁
    apply (hf' t).test_image h₁
    intro a
    obtain ⟨x,hx⟩ := hon t h₁ a.val a.property
    exact ⟨x,Subtype.ext hx⟩
  · have e : (fun x => M'.P (assemble F' x)) = (fun x => M.P (assemble F x)) := by
      funext x
      change M.P (recombine E G (assemble F' x)) = _
      congr 1
      funext t
      exact sub_add_cancel (F t x)
        ((Pi.single s (G (assemble (H:=fun _ => V) D x)) : ∀ u, (M.H u).obj) t)
    exact congrArg law e

#print axioms recode
end Model

end
end BiasSpectrum
