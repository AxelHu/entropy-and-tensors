import BiasSpectrum.Incidence
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Basic

/-! Append a finite alphabet of labels at proper sub-supports and
retain a residual atom in a strict subgroup at the old support. -/
namespace BiasSpectrum
open Set Filter Topology
noncomputable section

open scoped BigOperators Classical
open scoped Ordinal

variable {κ A : Type} [DecidableEq κ] [Fintype κ] [AddCommGroup A]
  {N : ℕ} [NeZero N]

namespace Model
variable (M : Model κ A N) {V : Type} [AddCommGroup V] [Fintype V]


abbrev Environment (V : Type) [AddCommGroup V] :=
  ∀ t, AddSubgroup ((M.H t).obj × V)

def envGroup (E : M.Environment V) (hv : ∀ v : V, N • v = 0) (t : Slot κ) : Space N where
  obj := E t
  ann := fun x => Subtype.ext (Prod.ext ((M.H t).ann x.val.1) (hv x.val.2))

variable {M} {s : Slot κ}

omit [Fintype κ] [NeZero N] [Fintype V] in
lemma project_compatible {Y : Slot κ → Type} [∀ t, AddCommGroup (Y t)]
    {G : (Slot κ → V) → (M.H s).obj} (hg : Respect (J:=fun _ => V) s G)
    (d : ∀ t, Y t →+ V) :
    Respect (J:=Y) s (fun x => G (fun t => d t (x t))) := by
  let f := fun x : ∀ t, Y t => fun t => d t (x t)
  have h : ∀ i x y, f (incident i x y) = incident (H:=fun _ => V) i (f x) (f y) := by
    intro i x y
    funext t
    by_cases ht : i ∈ t.val <;> simp [f,incident,ht]
  have ha : ∀ y z, f (y+z) = f y + f z := by
    intro y z;funext t;simp [f]
  change Respect s (fun x => G (f x))
  constructor
  · intro i hi x y z
    dsimp only
    rw [h,h,h,ha,hg.1 i hi _ _ _]
  · intro i hi x y
    dsimp only
    rw [h,hg.2 i hi]

def recombine (E : M.Environment V) (G : (Slot κ → V) → (M.H s).obj)
    (x : ∀ t, E t) : ∀ t, (M.H t).obj :=
  fun t => (x t).val.1 + (Pi.single s (G (fun u => (x u).val.2)) : ∀ u, (M.H u).obj) t

omit [Fintype κ] [NeZero N] [Fintype V] in
lemma recombine_good (E : M.Environment V) {G : (Slot κ → V) → (M.H s).obj}
    (hg : Respect (J:=fun _ => V) s G) : Compatible (recombine E G) := by
  intro t
  let d : ∀ t, E t →+ V :=
    fun t => (AddMonoidHom.snd _ _).comp (E t).subtype
  let c : ∀ t, E t →+ (M.H t).obj :=
    fun t => (AddMonoidHom.fst _ _).comp (E t).subtype
  by_cases e : t = s
  · subst t
    simp only [recombine,Pi.single_eq_same]
    exact (Respect.proj (J:=fun i => ↥(E i)) s (c s)).add (project_compatible hg d)
  · simp only [recombine,Pi.single_eq_of_ne e,add_zero]
    exact Respect.proj (J:=fun i => ↥(E i)) t (c t)

def enlarged (E : M.Environment V) (hv : ∀ v : V, N • v = 0)
    {G : (Slot κ → V) → (M.H s).obj} (hg : Respect (J:=fun _ => V) s G) :
    Model κ A N where
  H := M.envGroup E hv
  P := fun x => M.P (recombine E G x)
  linear := M.linear.change (recombine_good E hg)

lemma bottom_factor {D : Type} [AddCommGroup D] [Fintype D] (L : AddSubgroup D) :
    Fintype.card (L.prod (⊥ : AddSubgroup V)) = Fintype.card L := by
  rw [Fintype.card_congr (L.prodEquiv (⊥ : AddSubgroup V)).toEquiv, Fintype.card_prod]
  simp

omit [NeZero N] in
lemma reduced_cost (E : M.Environment V) (hv : ∀ v : V, N • v = 0)
    {G : (Slot κ → V) → (M.H s).obj} (hg : Respect (J:=fun _ => V) s G)
    (hs : 2 ≤ s.val.card) (L : AddSubgroup (M.H s).obj)
    (hl : primeLength (Fintype.card L) < M.cost s)
    (he : E s = L.prod ⊥)
    (ht : ∀ t, s ≠ t → s.val.card ≤ t.val.card → E t = AddSubgroup.prod ⊤ ⊥) :
    (enlarged E hv hg).weight < M.weight := by
  unfold weight
  apply counts_drop (s:=s) (size:=fun t : Slot κ => t.val.card) hs
  · have h : s.val.card ≤ Fintype.card κ := Finset.card_le_univ _
    omega
  · change primeLength (Fintype.card (E s)) < _
    rw [he,bottom_factor]
    exact hl
  intro t hn hc
  change primeLength (Fintype.card (E t)) = primeLength (Fintype.card (M.H t).obj)
  rw [ht t hn hc,bottom_factor]
  simp

omit [NeZero N] in
lemma reduced_faithful (E : M.Environment V) (hv : ∀ v : V, N • v = 0)
    {G : (Slot κ → V) → (M.H s).obj} (hg : Respect (J:=fun _ => V) s G)
    (L : AddSubgroup (M.H s).obj)
    (he : E s = L.prod ⊥)
    (ht : ∀ t, s ≠ t → s.val.card ≤ t.val.card → E t = AddSubgroup.prod ⊤ ⊥)
    (hf : M.Faithful) : (enlarged E hv hg).Faithful := by
  intro t htop
  obtain ⟨g,hg',hg''⟩ := hf t htop
  let d : E t →+ (M.H t).obj := (AddMonoidHom.fst _ _).comp (E t).subtype
  have hz : ∀ z : E t, z.val.2 = 0 := by
    rintro ⟨z,hz⟩
    rcases eq_or_ne s t with e|e
    · subst t;rw [he] at hz;exact hz.2
    · rw [ht t e (by rw [htop];exact Finset.card_le_univ _)] at hz
      exact hz.2
  refine ⟨g.comp d,fun x y he => Subtype.ext (Prod.ext (hg' he) ((hz x).trans (hz y).symm)),?_⟩
  change ∀ (x : ∀ u, E u) (z : E t),
    M.P (recombine E G (x + Pi.single t z)) = M.P (recombine E G x) + g (d z)
  intro x z
  have hv' : (fun u => ((x + Pi.single t z : ∀ i, E i) u).val.2) = (fun u => (x u).val.2) := by
    funext u
    rcases eq_or_ne u t with e|e
    · subst u
      exact (hz _).trans (hz _).symm
    · simp [Pi.single_eq_of_ne e]
  have hr : recombine E G (x + Pi.single t z) = recombine E G x + Pi.single t (d z) := by
    funext u
    rw [Pi.add_apply]
    unfold recombine
    rw [hv']
    rcases eq_or_ne u t with e|e
    · subst u
      simp only [Pi.add_apply,Pi.single_eq_same]
      change (x t).val.1 + d z + _ = _
      abel
    · simp [Pi.single_eq_of_ne e]
  rw [hr,hg'']

end Model

end
end BiasSpectrum
