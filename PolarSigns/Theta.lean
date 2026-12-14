import PolarSigns.Framed
import Mathlib.Tactic.FinCases

/-!
The seven-site theta graph: 0-1-2, 0-3-4-2, 0-5-6-2.
The last edge 6-2 stores one invertible shift on the first endpoint.
-/
namespace PolarSigns
variable {X Y T : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup T]

def pathEq (B : X →+ X →+ T) (C : Y →+ Y →+ T)
    (f : Fin 7 → X →+ Y) (g : Fin 7 → Y →+ X) (i j : Fin 7) :=
  ∀ x y, C (f i x) y = B x (g j y)

def bothWays (i j : Fin 7) (h : Fin 7 → Fin 7 → Prop) : Prop := h i j ∧ h j i

def bare (h : Fin 7 → Fin 7 → Prop) :=
  bothWays 0 1 h ∧ bothWays 1 2 h ∧ bothWays 2 4 h ∧ bothWays 4 3 h ∧
  bothWays 3 0 h ∧ bothWays 0 5 h ∧ bothWays 5 6 h

theorem constant7 {U : Type*} (f : Fin 7 → U) (h : Fin 7 → Fin 7 → Prop)
    (eq : ∀ {i j k}, h i k → h j k → f i = f j)
    (H : bare h) (i : Fin 7) : f i = f 0 := by
  rcases H with ⟨⟨a,b⟩,⟨c,d⟩,⟨r,s⟩,⟨t,u⟩,⟨v,w⟩,⟨k,l⟩,m,n⟩
  have e2 := eq d a
  have e3 := (eq u r).trans e2
  have e1 := (eq b v).trans e3
  have e4 := eq t w
  have e5 := (eq l b).trans e1
  have e6 := eq n k
  fin_cases i
  · rfl
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5
  · exact e6

theorem arrows7 {B : X →+ X →+ T} {C : Y →+ Y →+ T}
    (left : Function.Injective C) (right : ∀ a b, (∀ x, B x a = B x b) → a = b)
    (f : Fin 7 → X →+ Y) (g : Fin 7 → Y →+ X) (h : bare (pathEq B C f g)) :
    (∀ i, f i = f 0) ∧ (∀ j, g j = g 0) := by
  constructor
  · refine constant7 f _ ?_ h
    intro i j k a b; ext x
    apply left; ext y
    exact (a x y).trans (b x y).symm
  · have h' : bare (fun i j => pathEq B C f g j i) := by
      rcases h with ⟨a,b,c,d,e,p,q⟩
      exact ⟨a.symm,b.symm,c.symm,d.symm,e.symm,p.symm,q.symm⟩
    refine constant7 g _ ?_ h'
    intro i j k a b; ext y
    apply right
    exact fun x => (a x y).symm.trans (b x y)

theorem twist {B : X →+ X →+ T} {C : Y →+ Y →+ T}
    (left : Function.Injective C)
    (f : X →+ Y) (g : Y →+ X) (N : X →+ X) (M : Y →+ Y)
    (eq : ∀ x y, C (f x) y = B x (g y)) :
    (∀ x y, C (f x + M (f x)) y = B (x + N x) (g y)) ↔
      ∀ x, f (N x) = M (f x) := by
  constructor
  · intro h x
    have e : f (x + N x) = f x + M (f x) := by
      apply left; ext y
      exact (eq _ _).trans (h _ _).symm
    rwa [map_add,add_right_inj] at e
  · intro h x y
    rw [← h,← map_add,eq]

theorem theta_frame {n : ℕ} [NeZero n]
    {B : X →+ X →+ T} {C : Y →+ Y →+ T}
    {N : Coeff n X} {M : Coeff n Y} (h : Framed N) (k : Framed M)
    (nd : Function.Injective C)
    {f : Fin 7 → Vec n X →+ Vec n Y} {g : Fin 7 → Vec n Y →+ Vec n X}
    (H : bare (fun i j => Adj B C (f i) (g j)))
    (hf : Inter N M (f 6)) (hg : Inter M N (g 6)) :
    ∃ p : X →+ Y, (∀ r x i, f r x i = p (x i)) ∧
      ∀ i j x, p (N i j x) = M i j (p x) := by
  have eq := constant7 f _ (by
    intro i j t a b; apply AddMonoidHom.ext; intro x; funext u
    apply nd; ext y
    have e := (a x (Pi.single u y)).trans (b x (Pi.single u y)).symm
    simp [Pi.single_apply,apply_ite] at e
    exact e) H
  have ad : Adj B C (f 6) (g 6) := by
    rw [eq 6,← eq 5]
    exact H.2.2.2.2.2.2.1
  obtain ⟨p,a,b⟩ := recover nd h k hf hg ad
  exact ⟨p,fun r x i => by rw [eq r,← eq 6,a],b⟩

end PolarSigns
