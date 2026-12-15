import LerayColours.Pure

/-! Eliminate far columns, then low rows, leaving one bidegree last. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

variable {P Q R : Family V} {f g : Co V k} {n m d : ℕ} {a : Arrow V k}

variable {z w : Pair V k} {s t : Finset V} {i j : ℕ}

def priority (d : ℕ) (s : Finset V) : ℕ := if d < #s then #s else d - #s
def key (d : ℕ) (s t : Finset V) := (priority d s, if d < #s then t else s)

def Leads (d : ℕ) (z : Pair V k) (s t : Finset V) :=
  z s t ≠ 0 ∧ ∀ u v, z u v ≠ 0 → priority d u ≤ priority d s
def Progress (d : ℕ) (z w : Pair V k) (s t : Finset V) :=
  ∀ u v, w u v ≠ 0 →
    priority d u < priority d s ∨ (z u v ≠ 0 ∧ key d u v ≠ key d s t) ∨
    (∃ v', z u v' ≠ 0 ∧ key d u v = key d u v' ∧ key d u v ≠ key d s t)

def Falls (a : Arrow V k) (P Q : Family V) (n d : ℕ) (z : Pair V k) (s t : Finset V) :=
  ∃ w, Rect a P Q n w ∧ Progress d z w s t ∧ (Primitive a P Q w → Primitive a P Q z)

section
omit [DecidableEq V]
lemma Leads.high (h : Leads d z s t) (hd : d ≤ #s) (u v) (he : z u v ≠ 0) :
    #u ≤ #s := by
  have := h.2 _ _ he
  unfold priority at this
  split_ifs at this <;> omega

lemma Leads.low (h : Leads d z s t) (hd : #s ≤ d) (u v) (he : z u v ≠ 0) :
    #s ≤ #u ∧ #u ≤ d := by
  have := h.2 _ _ he
  unfold priority at this
  split_ifs at this <;> omega

end

lemma Rect.col (h : Rect a P Q n z) (he : z s t ≠ 0)
    (hm : ∀ u v, z u v ≠ 0 → #u ≤ #s) :
    Carry P (column z t) ∧ Degree (#s) (column z t) ∧ Cycle a P (column z t) := by
  refine ⟨fun u h' => (h.inside u t h').1,fun u h' => ?_,?_⟩
  · have := h.size _ _ he
    have := h.size u t h'
    omega
  intro u hu
  by_cases hj : #u ≤ #s
  · apply a.vac
    intro x hx
    by_contra hg
    have := h.size _ _ he
    have := h.size (u.erase x) t hg
    have := card_pos.mpr ⟨x,hx⟩
    have := card_erase_of_mem hx
    omega
  have e : a.δ (z u) t = 0 := a.vac fun _ _ => by_contra (fun hh => hj (hm _ _ hh))
  have h' := h.cycle u hu t (h.inside _ _ he).2
  rwa [e,mul_zero,add_zero] at h'

lemma Rect.row (h : Rect a P Q n z) (he : z s t ≠ 0)
    (hm : ∀ u v, z u v ≠ 0 → #s ≤ #u) :
    Carry Q (z s) ∧ Degree (#t) (z s) ∧ Cycle a Q (z s) := by
  refine ⟨fun v h' => (h.inside s v h').2,fun v h' => ?_,?_⟩
  · have := h.size _ _ he
    have := h.size s v h'
    omega
  intro v hv
  have e : a.δ (column z v) s = 0 := by
    apply a.vac
    intro x hx
    by_contra hg
    have := hm (s.erase x) v hg
    have := card_pos.mpr ⟨x,hx⟩
    have := card_erase_of_mem hx
    omega
  have h' := h.cycle s (h.inside _ _ he).1 v hv
  rw [e,zero_add] at h'
  exact (mul_eq_zero.mp h').resolve_left (eps_ne _ _)

end LerayColours
