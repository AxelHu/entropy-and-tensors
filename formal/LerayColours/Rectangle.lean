import LerayColours.Patch

/-! Elementary cochains on a rectangle of relative families. -/
noncomputable section
namespace LerayColours
open Finset
open scoped Classical

abbrev Pair (V k : Type*) := Finset V → Finset V → k

variable {V : Type*} [DecidableEq V] {k : Type*} [Field k]

variable {P Q R : Family V} {f g : Co V k} {n m d : ℕ} {a : Arrow V k}

variable {z w : Pair V k} {s t : Finset V} {i j : ℕ}

def column (z : Pair V k) (t : Finset V) : Co V k := fun s => z s t

def eps (k : Type*) [Field k] (s : Finset V) : k := (-1 : k)^#s

def product (f g : Co V k) : Pair V k := fun s t => f s * g t

def Supported (P Q : Family V) (z : Pair V k) :=
  ∀ s t, z s t ≠ 0 → s ∈ P ∧ t ∈ Q

def step (a : Arrow V k) (P Q : Family V) (z : Pair V k) : Pair V k :=
  fun s t => if s ∈ P ∧ t ∈ Q then a.δ (column z t) s + eps k s * a.δ (z s) t else 0

structure Rect (a : Arrow V k) (P Q : Family V) (n : ℕ) (z : Pair V k) : Prop where
  inside : Supported P Q z
  size : ∀ s t, z s t ≠ 0 → #s + #t = n
  cycle : ∀ s ∈ P, ∀ t ∈ Q, a.δ (column z t) s + eps k s * a.δ (z s) t = 0

def Primitive (a : Arrow V k) (P Q : Family V) (z : Pair V k) :=
  ∃ w : Pair V k, Supported P Q w ∧ step a P Q w = z

omit [DecidableEq V] in
lemma eps_ne (k : Type*) [Field k] (s : Finset V) : eps k s ≠ 0 :=
  pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)

lemma eps_drop (k : Type*) [Field k] {x : V} (hx : x ∈ s) :
    eps k (s.erase x) = -eps k s := by
  have hh : #s = #(s.erase x)+1 := by
    rw [card_erase_of_mem hx]
    have := card_pos.mpr ⟨x,hx⟩
    omega
  rw [eps,eps,hh,pow_succ]
  ring

omit [DecidableEq V] in
lemma Supported.out (h : Supported P Q z) (he : ¬(s ∈ P ∧ t ∈ Q)) : z s t = 0 :=
  by_contra fun hn => he (h _ _ hn)

omit [DecidableEq V] in
lemma Supported.prod (cf : Carry P f) (cg : Carry Q g) : Supported P Q (product f g) :=
  fun _ _ h => ⟨cf _ (left_ne_zero_of_mul h),cg _ (right_ne_zero_of_mul h)⟩

lemma step_in (a : Arrow V k) (P Q : Family V) (z : Pair V k) :
    Supported P Q (step a P Q z) := by
  intro s t h
  by_contra hn
  exact h (if_neg hn)

lemma step_yes (a : Arrow V k) (z : Pair V k) (hs : s ∈ P) (ht : t ∈ Q) :
    step a P Q z s t = a.δ (column z t) s + eps k s * a.δ (z s) t := if_pos ⟨hs,ht⟩

lemma Primitive.add (h : Primitive a P Q (z - w)) (g : Primitive a P Q w) :
    Primitive a P Q z := by
  obtain ⟨u,cu,eu⟩ := h
  obtain ⟨v,cv,ev⟩ := g
  refine ⟨u+v,fun s t he => ?_,?_⟩
  · by_contra hn
    exact he (by simp [cu.out hn,cv.out hn])
  have hh : step a P Q (u+v) = step a P Q u + step a P Q v := by
    funext s t
    by_cases hs : s ∈ P ∧ t ∈ Q
    · simp only [Pi.add_apply,step_yes _ _ hs.1 hs.2,
        show column (u+v) t = column u t + column v t from rfl,a.add]
      ring
    simp [step,hs]
  rw [hh,eu,ev,sub_add_cancel]

end LerayColours
