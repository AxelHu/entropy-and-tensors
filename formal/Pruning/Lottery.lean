import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite random choices. No measure-theoretic assumptions are needed. -/
open Finset
namespace Pruning
set_option maxHeartbeats 1200000

inductive Mix (A : Type) where
  | sure (x : A)
  | flip (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) (L R : Mix A)

namespace Mix
variable {A B : Type}
noncomputable section

def avg (L : Mix A) (f : A → ℝ) : ℝ := match L with
  | sure x => f x
  | flip p _ _ L R => p * L.avg f + (1-p) * R.avg f

def all (L : Mix A) (P : A → Prop) : Prop := match L with
  | sure x => P x
  | flip _ _ _ L R => L.all P ∧ R.all P

def bind (L : Mix A) (f : A → Mix B) : Mix B := match L with
  | sure x => f x
  | flip p h h' L R => flip p h h' (L.bind f) (R.bind f)

def map (L : Mix A) (f : A → B) : Mix B := L.bind (fun x => sure (f x))

variable {L : Mix A} {P Q : A → Prop}
theorem mono (h : L.all P) (e : ∀ x, P x → Q x) : L.all Q := by
  induction L with
  | sure x => exact e x h
  | flip _ _ _ _ _ l r => exact ⟨l h.1, r h.2⟩

theorem top (L : Mix A) (P : A → Prop) (h : ∀ x, P x) : L.all P := by
  induction L with
  | sure x => exact h x
  | flip _ _ _ _ _ l r => exact ⟨l,r⟩

theorem join (h : L.all P) (e : L.all Q) : L.all (fun x => P x ∧ Q x) := by
  induction L with
  | sure x => exact ⟨h,e⟩
  | flip _ _ _ _ _ l r => exact ⟨l h.1 e.1,r h.2 e.2⟩

theorem comp {f : A → Mix B} {R : B → Prop} (h : L.all P)
    (e : ∀ x, P x → (f x).all R) : (L.bind f).all R := by
  induction L with
  | sure x => exact e x h
  | flip _ _ _ _ _ l r => exact ⟨l h.1,r h.2⟩

theorem change {f : A → B} {R : B → Prop} (h : L.all P)
    (e : ∀ x, P x → R (f x)) : (L.map f).all R := comp h e

theorem lower {f g : A → ℝ} (h : L.all P) (e : ∀ x, P x → f x ≤ g x) :
    L.avg f ≤ L.avg g := by
  induction L with
  | sure x => exact e x h
  | flip p hp hp' _ _ l r =>
    exact add_le_add (mul_le_mul_of_nonneg_left (l h.1) hp)
      (mul_le_mul_of_nonneg_left (r h.2) (sub_nonneg.mpr hp'))

theorem cong {f g : A → ℝ} (h : L.all P) (e : ∀ x, P x → f x = g x) :
    L.avg f = L.avg g := le_antisymm
      (lower h (fun x hx => (e x hx).le)) (lower h (fun x hx => (e x hx).ge))

theorem bind_avg (L : Mix A) (f : A → Mix B) (g : B → ℝ) :
    (L.bind f).avg g = L.avg (fun x => (f x).avg g) := by
  induction L with
  | sure x => rfl
  | flip p hp hp' _ _ l r => simp only [bind, avg, l, r]

theorem map_avg (L : Mix A) (f : A → B) (g : B → ℝ) :
    (L.map f).avg g = L.avg (fun x => g (f x)) := bind_avg L _ _

theorem const (L : Mix A) (c : ℝ) : L.avg (fun _ => c) = c := by
  induction L with
  | sure => rfl
  | flip _ _ _ _ _ l r => rw [avg, l, r]; ring

theorem add (L : Mix A) (f g : A → ℝ) :
    L.avg (fun x => f x + g x) = L.avg f + L.avg g := by
  induction L with
  | sure => rfl
  | flip _ _ _ _ _ l r => rw [avg, l, r, avg, avg]; ring

theorem left (L : Mix A) (c : ℝ) (f : A → ℝ) :
    L.avg (fun x => c * f x) = c * L.avg f := by
  induction L with
  | sure => rfl
  | flip _ _ _ _ _ l r => rw [avg, l, r, avg]; ring

theorem right (L : Mix A) (f : A → ℝ) (c : ℝ) :
    L.avg (fun x => f x * c) = L.avg f * c := by
  simpa only [mul_comm c] using L.left c f

theorem sum {ι : Type} (L : Mix A) (s : Finset ι) (f : A → ι → ℝ) :
    L.avg (fun x => ∑ i ∈ s, f x i) = ∑ i ∈ s, L.avg (fun x => f x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [const]
  | insert i s hi ih => simp only [sum_insert hi, add, ih]

end

end Mix

end Pruning
