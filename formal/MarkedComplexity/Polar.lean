import MarkedComplexity.Bold
import MarkedComplexity.Phase
import Mathlib.Tactic.Abel

namespace MarkedComplexity.Deduction
open Finset
variable {A : Type} [AddCommGroup A] {n : ℕ}
abbrev far : Corners := (1,1,1)

def third (f : Word n → A) (x y z : Word n) : A :=
  f (x + y + z) - f (x + y) - f (x + z) - f (y + z) +
  f x + f y + f z - f 0

def Quad (f : Word n → A) : Prop := ∀ x y z, third f x y z = 0

def cornerValue (f : Test box n A) (c : Corners) (x y z : Word n) :=
  f c (c.1 • x + c.2.1 • y + c.2.2 • z)

lemma total (f : Test box n A) (h : Exact box f) (x y z : Word n) :
    ∑ c : Corners, cornerValue f c x y z = ∑ c : Corners, f c (0 : Word n) := by
  have hx := h (fun i ↦ (0,x i,y i,z i)) (fun _ ↦ (0,0,0,0))
  change (∑ c : Corners, f c (fun i ↦ vertex c (0,x i,y i,z i))) =
    ∑ c : Corners, f c (fun _ ↦ vertex c (0,0,0,0)) at hx
  simpa only [vertex, zero_add,mul_zero, cornerValue, ← Pi.add_def,
    ← Pi.smul_def, ← Pi.zero_def] using hx

lemma binary (a : F) : a = 0 ∨ a = 1 := by revert a; decide

lemma miss (g : Word n → A) (x y z : Word n) (h : x = 0 ∨ y = 0 ∨ z = 0) :
    third g x y z = 0 := by
  rcases h with rfl|rfl|rfl <;> simp only [third,zero_add,add_zero] <;> abel

theorem quadratic (f : Test box n A) (h : Exact box f) : Quad (f far) := by
  intro x y z
  have hs : ∑ c : Corners, third (f c) (c.1 • x) (c.2.1 • y) (c.2.2 • z) = 0 := by
    have e : ∀ c : Corners,
        third (f c) (c.1 • x) (c.2.1 • y) (c.2.2 • z) =
          cornerValue f c x y z - cornerValue f c x y 0 - cornerValue f c x 0 z -
          cornerValue f c 0 y z + cornerValue f c x 0 0 + cornerValue f c 0 y 0 +
          cornerValue f c 0 0 z - f c (0 : Word n) := by
      intro c
      simp [cornerValue,third]
    simp only [e, sum_sub_distrib, sum_add_distrib, total f h]
    abel
  rw [sum_eq_single far] at hs
  · simpa only [far,one_smul] using hs
  · rintro ⟨a,b,c⟩ _ hne
    refine miss _ _ _ _ ?_
    rcases binary a with rfl|rfl
    · exact Or.inl (zero_smul _ _)
    rcases binary b with rfl|rfl
    · exact Or.inr (Or.inl (zero_smul _ _))
    rcases binary c with rfl|rfl
    · exact Or.inr (Or.inr (zero_smul _ _))
    exact (hne rfl).elim
  · simp

def pol (f : Word n → A) (x y : Word n) : A :=
  f (x + y) - f x - f y + f 0

variable {f : Word n → A}

lemma pol_right (q : Quad f) (x y z : Word n) :
    pol f x (y + z) = pol f x y + pol f x z := by
  rw [← sub_eq_zero, ← q x y z]
  simp only [pol,third,add_assoc]
  abel

lemma twice_zero (x : Word n) : x + x = 0 := by
  funext i
  exact (show ∀ a : F, a + a = 0 by decide) (x i)

lemma twice_pol (q : Quad f) (x y : Word n) :
    pol f x y + pol f x y = 0 := by
  rw [← pol_right q,twice_zero]
  simp [pol]

lemma four_single (q : Quad f) (x : Word n) : (4 : ℤ) • (f x - f 0) = 0 := by
  have h := twice_pol q x x
  rw [← neg_eq_zero, ← h]
  simp only [pol,twice_zero]
  abel

end MarkedComplexity.Deduction
